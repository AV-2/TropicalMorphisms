/* Thin C interface to nauty 2.8.9 for the Rust port.
 *
 * The option and statistics blocks are filled here, by the C compiler, so the Rust side never
 * mirrors nauty's structs: it passes plain arrays and reads back a tm_stats.
 *
 * Compiled with -DUSE_TLS -DWORDSIZE=64, like nauty_jll's libnautyTL (the library
 * TropicalMorphisms/src/canonical.jl calls). The generator callback is per thread.
 */
#include "nauty.h"
#include "nausparse.h"
#include "traces.h"

typedef struct {
    double grpsize1;              /* |Aut| = grpsize1 * 10^grpsize2 */
    int grpsize2;
    int numorbits;
    int numgenerators;
    int errstatus;
    unsigned long numnodes;       /* nodes of the search tree (1: refinement alone was discrete) */
    unsigned long numbadleaves;   /* nauty only */
    int maxlevel;                 /* nauty: maxlevel; Traces: treedepth */
} tm_stats;

typedef void (*tm_gen_cb)(void *ctx, const int *perm, int n);

static TLS_ATTR tm_gen_cb cur_cb = NULL;
static TLS_ATTR void *cur_ctx = NULL;

static void
nauty_autom(int count, int *perm, int *orbits, int numorbits, int stabvertex, int n)
{
    if (cur_cb) cur_cb(cur_ctx, perm, n);
}

static void
traces_autom(int count, int *perm, int n)
{
    if (cur_cb) cur_cb(cur_ctx, perm, n);
}

/* gtools.c's gt_abort, which Traces calls on fatal errors (the rest of gtools.c is not needed). */
void
gt_abort(const char *msg)
{
    if (msg) fprintf(stderr, "%s", msg);
    exit(1);
}

int tm_wordsize(void) { return WORDSIZE; }
const char *tm_nautyversion(void) { return NAUTYVERSION; }

/* The options of canonical.jl: DEFAULTOPTIONS_GRAPH with getcanon = 1, defaultptn = 0 and the
 * automorphism callback always installed (it records generators only when cb != NULL). */
static void
dense_options(optionblk *o)
{
    DEFAULTOPTIONS_GRAPH(d);
    *o = d;
    o->getcanon = TRUE;
    o->digraph = FALSE;
    o->writeautoms = FALSE;
    o->writemarkers = FALSE;
    o->defaultptn = FALSE;
    o->cartesian = FALSE;
    o->linelength = 78;
    o->outfile = NULL;
    o->userrefproc = NULL;
    o->userautomproc = nauty_autom;
    o->userlevelproc = NULL;
    o->usernodeproc = NULL;
    o->usercanonproc = NULL;
    o->invarproc = NULL;
    o->tc_level = 100;
    o->mininvarlevel = 0;
    o->maxinvarlevel = 1;
    o->invararg = 0;
    o->dispatch = &dispatch_graph;
    o->schreier = FALSE;
    o->extra_options = NULL;
}

static void
copy_stats(const statsblk *s, tm_stats *st)
{
    st->grpsize1 = s->grpsize1;
    st->grpsize2 = s->grpsize2;
    st->numorbits = s->numorbits;
    st->numgenerators = s->numgenerators;
    st->errstatus = s->errstatus;
    st->numnodes = s->numnodes;
    st->numbadleaves = s->numbadleaves;
    st->maxlevel = s->maxlevel;
}

/* densenauty on the n x m words g (not changed). lab/ptn: the initial partition on entry, lab the
 * canonical labelling on exit. canong: n*m words. */
int
tm_dense(graph *g, int *lab, int *ptn, int *orbits, int m, int n, graph *canong,
         tm_gen_cb cb, void *ctx, tm_stats *st)
{
    optionblk options;
    statsblk stats;
    dense_options(&options);
    cur_cb = cb;
    cur_ctx = ctx;
    densenauty(g, lab, ptn, orbits, &options, &stats, m, n, canong);
    cur_cb = NULL;
    cur_ctx = NULL;
    copy_stats(&stats, st);
    return stats.errstatus;
}

static void
wrap(sparsegraph *sg, size_t *v, int *d, int *e, int n, size_t nde)
{
    SG_INIT(*sg);
    sg->nv = n;
    sg->nde = nde;
    sg->v = v;
    sg->d = d;
    sg->e = e;
    sg->vlen = (size_t)n;
    sg->dlen = (size_t)n;
    sg->elen = nde;
}

/* The canonical graph lives in the caller's arrays cv (n), cd (n), ce (nde); nauty and Traces only
 * reallocate when these are too small, which they never are. Its adjacency lists are sorted on
 * return. Returns -1 if a library replaced the caller's arrays anyway. */
static int
finish_canon(sparsegraph *cg, size_t *cv, int *cd, int *ce)
{
    if (cg->v != cv || cg->d != cd || cg->e != ce) return -1;
    sortlists_sg(cg);
    return 0;
}

int
tm_sparse(size_t *v, int *d, int *e, int n, size_t nde, int *lab, int *ptn, int *orbits,
          size_t *cv, int *cd, int *ce, tm_gen_cb cb, void *ctx, tm_stats *st)
{
    DEFAULTOPTIONS_SPARSEGRAPH(options);
    statsblk stats;
    sparsegraph sg, cg;
    wrap(&sg, v, d, e, n, nde);
    wrap(&cg, cv, cd, ce, n, nde);
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    options.userautomproc = nauty_autom;
    cur_cb = cb;
    cur_ctx = ctx;
    sparsenauty(&sg, lab, ptn, orbits, &options, &stats, &cg);
    cur_cb = NULL;
    cur_ctx = NULL;
    copy_stats(&stats, st);
    if (finish_canon(&cg, cv, cd, ce) != 0) return -1;
    return stats.errstatus;
}

int
tm_traces(size_t *v, int *d, int *e, int n, size_t nde, int *lab, int *ptn, int *orbits,
          size_t *cv, int *cd, int *ce, tm_gen_cb cb, void *ctx, tm_stats *st)
{
    DEFAULTOPTIONS_TRACES(options);
    TracesStats stats;
    sparsegraph sg, cg;
    wrap(&sg, v, d, e, n, nde);
    wrap(&cg, cv, cd, ce, n, nde);
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    options.userautomproc = cb ? traces_autom : NULL;
    cur_cb = cb;
    cur_ctx = ctx;
    Traces(&sg, lab, ptn, orbits, &options, &stats, &cg);
    cur_cb = NULL;
    cur_ctx = NULL;
    st->grpsize1 = stats.grpsize1;
    st->grpsize2 = stats.grpsize2;
    st->numorbits = stats.numorbits;
    st->numgenerators = stats.numgenerators;
    st->errstatus = stats.errstatus;
    st->numnodes = stats.numnodes;
    st->numbadleaves = 0;
    st->maxlevel = stats.treedepth;
    if (finish_canon(&cg, cv, cd, ce) != 0) return -1;
    return stats.errstatus;
}
