"""
bfs.py -- parallel BFS over FD_g by repeated deformation across codimension-1 walls.

usage: bfs.py g [--workers 16] [--max-seconds N] [--batch B] [--db fd_g.sqlite] [--tag TAG]

* start from the caterpillar-of-loops seeds, repeatedly apply the deformation step to every edge of every
  discovered FD morphism, deduplicate by canonical form (nauty certificate digest)
* results stored in SQLite (fd, htypes, walls, cones tables); progress logged every 60 s
"""
import os
import sys
import time
import json
import sqlite3
import argparse
import hashlib
from collections import defaultdict, deque, Counter
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
import multiprocessing as mp
import mmap

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from tmcore import (PartTable, GD, analyze_graph, canon_morphism, canon_reduced, canon_H, fd_analyze, check_properties,
                    row_numerators, scale_rows, lcm_upto)
import deform as D
from blowup import dtm_to_gd
from seeds import ballot_sequences, caterpillar_seed

_CTX = None
_WALLTAB = None
_NODETAB = None


def init_worker(g, opts):
    global _CTX
    _CTX = D.Ctx(g, walltab=_WALLTAB, **opts)


def node_meta_from_chamber(ctx, ch):
    hd = canon_H(ch.Gp)
    viol = check_properties(ch.Tp, ch.Gp, ctx.g, None, ch.ds_native, ch.detB, ch.lT)
    return (hd, abs(ch.detB), ch.D, ch.lT, ch.mult, tuple(viol), len(ch.anomaly))


def work(tasks):
    """tasks: list of (digest, blob).  Returns (new_nodes, walls, drops, tm, cnt, anomalies)"""
    ctx = _CTX
    tm0 = dict(ctx.tm)
    cnt0 = dict(ctx.cnt)
    new_nodes = []
    walls = []
    drops = Counter()
    skips = Counter()
    anomalies = []
    nprocessed = 0
    for (dg, blob, sdepth) in tasks:
        M = GD.from_blob(blob)
        nprocessed += 1
        for t1 in range(M.ne):
            res = D.deform_edge(ctx, M, t1, dg)
            if res.status == "drop":
                drops[res.valw] += 1
                continue
            if res.status == "skip":
                skips[res.label] += 1
                continue
            for ch in res.chambers:
                if ch.digest not in ctx.seen:
                    ctx.seen.add(ch.digest)
                    if _NODETAB is not None and D.claim_wall(_NODETAB, ch.digest):
                        continue
                    t0 = D._clock()
                    Mn = dtm_to_gd(ch.Tp, ch.Gp, ctx.d, ctx.PT, GD)
                    meta = node_meta_from_chamber(ctx, ch)
                    ctx.tm["meta"] += D._clock() - t0
                    new_nodes.append((ch.digest, Mn.blob(), meta, sdepth + 1))
            sig = hashlib.blake2b(b"".join(sorted(c.digest for c in res.uniq)), digest_size=8).digest()
            full = None
            if not res.recheck:
                full = [(c.ctype, c.sign, c.mult, c.digest, c.S, c.newcol) for c in res.uniq]
            walls.append((res.wall_digest, res.label, len(res.uniq), res.n_spec, res.balanced,
                          res.balanced_spec, sig, res.ncand, res.nfd, full,
                          res.bal_detail if not res.balanced else None,
                          tuple(a[:200] for a in res.anomalies[:3]) if res.anomalies else ()))
            if res.anomalies or not res.balanced:
                anomalies.append((dg, t1, res.label, tuple(a[:300] for a in res.anomalies[:3]), res.bal_detail,
                                  res.balanced, res.balanced_spec))
    tm = {k: v - tm0.get(k, 0.0) for k, v in ctx.tm.items()}
    cnt = {k: v - cnt0.get(k, 0) for k, v in ctx.cnt.items()}
    return (new_nodes, walls, dict(drops), tm, cnt, anomalies, nprocessed, dict(skips))


SCHEMA = """
CREATE TABLE IF NOT EXISTS fd(
  id INTEGER PRIMARY KEY, digest BLOB UNIQUE, datum BLOB, hid INTEGER, det_num INTEGER, det_den INTEGER,
  mult INTEGER, D INTEGER, lT INTEGER, depth INTEGER, nviol INTEGER);
CREATE TABLE IF NOT EXISTS htypes(hid INTEGER PRIMARY KEY, digest BLOB UNIQUE, nfd INTEGER);
CREATE TABLE IF NOT EXISTS walls(
  id INTEGER PRIMARY KEY, digest BLOB UNIQUE, valw INTEGER, kind TEXT, r0 INTEGER, nd INTEGER,
  ncones INTEGER, nspec INTEGER, balanced INTEGER, balanced_spec INTEGER, ncand INTEGER, ninst INTEGER);
CREATE TABLE IF NOT EXISTS cones(
  wall_id INTEGER, ctype INTEGER, sign INTEGER, mult INTEGER, fd_key BLOB, split BLOB, newcol BLOB);
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("g", type=int)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--max-seconds", type=float, default=0)
    ap.add_argument("--batch", type=int, default=0)
    ap.add_argument("--db", default=None)
    ap.add_argument("--tag", default="")
    ap.add_argument("--no-prune-cm", action="store_true")
    ap.add_argument("--no-dng", action="store_true")
    ap.add_argument("--no-db", action="store_true")
    ap.add_argument("--no-walltab", action="store_true", help="process every wall instance (no skipping of already processed walls)")
    ap.add_argument("--walltab-bits", type=int, default=24)
    ap.add_argument("--recheck", type=float, default=0.02, help="probability to re-process an already processed wall")
    ap.add_argument("--full-canon", action="store_true", help="use the full canonical form (T, G incl. dangling)")
    args = ap.parse_args()
    g = args.g
    d = g // 2 + 1
    PT = PartTable.get(d)
    tag = args.tag
    dbpath = args.db or os.path.join(HERE, "fd_g%d%s.sqlite" % (g, tag))
    logpath = os.path.join(HERE, "progress_g%d%s.log" % (g, tag))
    sumpath = os.path.join(HERE, "summary_g%d%s.json" % (g, tag))
    anompath = os.path.join(HERE, "anomalies_g%d%s.jsonl" % (g, tag))
    batch = args.batch or (4 if g <= 4 else 2 if g == 6 else 1)
    opts = dict(prune_cm=not args.no_prune_cm, dng=not args.no_dng, reduced=not args.full_canon,
                recheck=args.recheck)
    global _WALLTAB, _NODETAB
    if not args.no_walltab:
        nslots = 1 << args.walltab_bits
        mm = mmap.mmap(-1, nslots * 8)
        _WALLTAB = memoryview(mm).cast("Q")
        mm2 = mmap.mmap(-1, nslots * 8)
        _NODETAB = memoryview(mm2).cast("Q")
    canon = canon_reduced if not args.full_canon else canon_morphism
    if os.path.exists(dbpath):
        os.remove(dbpath)
    db = None
    if not args.no_db:
        db = sqlite3.connect(dbpath)
        db.execute("PRAGMA journal_mode=OFF")
        db.execute("PRAGMA synchronous=OFF")
        db.executescript(SCHEMA)
    log = open(logpath, "w")
    anomf = open(anompath, "w")

    def logline(s):
        log.write(s + "\n")
        log.flush()
        print(s, flush=True)

    t_start = time.time()
    known = {}            # digest -> node id
    depth_of = {}
    htypes = {}           # H digest -> hid
    hcount = Counter()
    mult_hist = Counter()
    viol_hist = Counter()
    viol_examples = []
    walls_seen = {}       # wall digest -> (wall id, signature)
    wall_inst = Counter()
    label_inst = defaultdict(Counter)      # label -> Counter(ncones)  (wall instances)
    label_distinct = defaultdict(Counter)  # label -> Counter(ncones)  (distinct walls)
    label_spec_distinct = defaultdict(Counter)
    label_ncand = defaultdict(Counter)
    drops_tot = Counter()
    label_skipped = Counter()
    skipped_total = 0
    tm_tot = Counter()
    cnt_tot = Counter()
    n_unbal = 0
    n_unbal_spec = 0
    n_anom_instances = 0
    sig_mismatch = 0
    queue = deque()
    processed = 0
    next_id = [0]
    rows_fd = []
    level_hist = Counter()
    rows_walls = []
    rows_cones = []
    nwalls_rows = [0]

    def add_node(dg, blob, meta, depth):
        nid = next_id[0]
        next_id[0] += 1
        known[dg] = nid
        hd, adet, Dd, lT, mult, viol, nanom = meta
        if hd not in htypes:
            htypes[hd] = len(htypes)
        hid = htypes[hd]
        hcount[hid] += 1
        mult_hist[mult] += 1
        if viol or nanom:
            for v in viol:
                viol_hist[v.split(":")[0]] += 1
            if len(viol_examples) < 50:
                viol_examples.append((nid, blob.hex(), list(viol)[:5]))
            anomf.write(json.dumps({"kind": "violation", "id": nid, "blob": blob.hex(), "viol": list(viol)[:10],
                                    "nanom": nanom}) + "\n")
        rows_fd.append((nid, dg, blob, hid, adet, Dd, mult, Dd, lT, depth, len(viol)))
        queue.append((dg, blob, depth))
        level_hist[depth] += 1
        return nid

    # ---- seeds ----
    seeds = []
    seen_seed = set()
    for b in ballot_sequences(g):
        M = caterpillar_seed(g, b)
        info = fd_analyze(M, PT, g)
        assert info is not None and not info.viol
        dg = canon(M, info.G)
        if dg in seen_seed:
            continue
        seen_seed.add(dg)
        hd = canon_H(info.G)
        meta = (hd, abs(info.detB), info.D, info.lT, info.mult, tuple(info.viol), 0)
        add_node(dg, M.blob(), meta, 0)
        seeds.append(dg)
    logline("g=%d d=%d seeds=%d (ballot sequences %d) workers=%d batch=%d opts=%s" %
            (g, d, len(seeds), len(ballot_sequences(g)), args.workers, batch, opts))

    ctx_mp = mp.get_context("fork")
    ex = ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx_mp, initializer=init_worker,
                             initargs=(g, opts))
    pending = {}
    last_log = time.time()
    last_commit = time.time()
    last_processed = 0
    last_t = time.time()
    maxout = args.workers * 3
    stop = False
    nwall_inst_total = 0
    failed_nodes = 0
    try:
        while True:
            now = time.time()
            if args.max_seconds and now - t_start > args.max_seconds and not stop:
                stop = True
                logline("time limit reached; draining outstanding tasks")
            while queue and len(pending) < maxout and not stop:
                tasks = []
                while queue and len(tasks) < batch:
                    tasks.append(queue.popleft())
                pending[ex.submit(work, tasks)] = tasks
            if not pending:
                break
            done, _ = wait(list(pending), timeout=5.0, return_when=FIRST_COMPLETED)
            for fut in done:
                tasks_done = pending.pop(fut)
                try:
                    new_nodes, walls, drops, tm, cnt, anomalies, npr, skips = fut.result()
                except Exception as exc:
                    import traceback
                    failed_nodes += len(tasks_done)
                    anomf.write(json.dumps({"kind": "worker-exception", "tb": traceback.format_exc()[-2000:],
                                            "tasks": [t[1].hex() for t in tasks_done]}) + "\n")
                    logline("WORKER EXCEPTION: %r (task of %d nodes skipped)" % (exc, len(tasks_done)))
                    continue
                processed += npr
                for k, v in drops.items():
                    drops_tot[k] += v
                for k, v in skips.items():
                    label_skipped[k] += v
                    skipped_total += v
                for k, v in tm.items():
                    tm_tot[k] += v
                for k, v in cnt.items():
                    cnt_tot[k] += v
                # parent depth bookkeeping: depth = (depth of source)+1 is not tracked per node; approximate by
                # processed-order BFS level using the number of processed nodes at discovery (cheap)
                for (dg, blob, meta, dpt) in new_nodes:
                    if dg not in known:
                        add_node(dg, blob, meta, dpt)
                for w in walls:
                    (wd, label, ncones, nspec, balanced, bal_spec, sig, ncand, nfd, full, baldet, anoms) = w
                    wall_inst[wd] += 1
                    nwall_inst_total += 1
                    label_inst[label][ncones] += 1
                    if not balanced:
                        n_unbal += 1
                    if not bal_spec:
                        n_unbal_spec += 1
                    if anoms:
                        n_anom_instances += 1
                    if wd not in walls_seen:
                        if full is None:
                            # first sighting by the parent but the worker had seen it: cannot happen unless
                            # another worker reported first; record without cones
                            full = []
                        wid = len(walls_seen)
                        walls_seen[wd] = (wid, sig)
                        label_distinct[label][ncones] += 1
                        label_spec_distinct[label][nspec] += 1
                        label_ncand[label][ncand] += 1
                        rows_walls.append([wid, wd, label[0], label[1], label[2], label[3], ncones, nspec,
                                           int(balanced), int(bal_spec), ncand, 0])
                        for (ctype, sign, mult, cdg, S, newcol) in full:
                            rows_cones.append((wid, ctype if ctype is not None else 0, sign, mult, cdg[:8],
                                               bytes(S), b"".join(int(x).to_bytes(2, "little", signed=False)
                                                                  for x in newcol)))
                    else:
                        if walls_seen[wd][1] != sig:
                            sig_mismatch += 1
                            anomf.write(json.dumps({"kind": "wall-signature-mismatch", "wall": wd.hex(),
                                                    "label": list(label)}) + "\n")
                for a in anomalies:
                    anomf.write(json.dumps({"kind": "wall-anomaly", "src": a[0].hex(), "t1": a[1],
                                            "label": list(a[2]), "anoms": list(a[3]), "bal": str(a[4]),
                                            "balanced": a[5], "balanced_spec": a[6]}) + "\n")
            if db is not None and (rows_fd or rows_walls or rows_cones) and (time.time() - last_commit > 5 or not pending):
                db.executemany("INSERT INTO fd VALUES (?,?,?,?,?,?,?,?,?,?,?)", rows_fd)
                db.executemany("INSERT INTO walls VALUES (?,?,?,?,?,?,?,?,?,?,?,?)", rows_walls)
                db.executemany("INSERT INTO cones VALUES (?,?,?,?,?,?,?)", rows_cones)
                db.commit()
                rows_fd.clear()
                rows_walls.clear()
                rows_cones.clear()
                last_commit = time.time()
            now = time.time()
            if now - last_log >= 60:
                rate = (processed - last_processed) / max(now - last_t, 1e-9)
                logline("t=%7.0fs discovered=%d processed=%d frontier=%d walls=%d (processed inst %d, skipped %d) Htypes=%d rate=%.2f nodes/s"
                        % (now - t_start, len(known), processed, len(queue) + sum(len(t) for t in pending.values()),
                           len(walls_seen), nwall_inst_total, skipped_total, len(htypes), rate))
                last_log = now
                last_processed = processed
                last_t = now
    finally:
        ex.shutdown(wait=True, cancel_futures=True)
    elapsed = time.time() - t_start
    completed = (not queue) and (not stop)
    # final DB flush
    if db is not None:
        db.executemany("INSERT INTO fd VALUES (?,?,?,?,?,?,?,?,?,?,?)", rows_fd)
        db.executemany("INSERT INTO walls VALUES (?,?,?,?,?,?,?,?,?,?,?,?)", rows_walls)
        db.executemany("INSERT INTO cones VALUES (?,?,?,?,?,?,?)", rows_cones)
        for wd, (wid, sig) in walls_seen.items():
            db.execute("UPDATE walls SET ninst=? WHERE id=?", (wall_inst[wd], wid))
        for hd, hid in htypes.items():
            db.execute("INSERT INTO htypes VALUES (?,?,?)", (hid, hd, hcount[hid]))
        db.commit()
        db.execute("CREATE INDEX IF NOT EXISTS fd_hid ON fd(hid)")
        db.commit()
    logline("%s: elapsed %.1fs discovered=%d processed=%d frontier=%d walls=%d Htypes=%d" %
            ("COMPLETED" if completed else "STOPPED", elapsed, len(known), processed, len(queue), len(walls_seen),
             len(htypes)))
    summary = dict(
        g=g, d=d, completed=completed, elapsed=elapsed, workers=args.workers, batch=batch, opts=opts,
        discovered=len(known), processed=processed, frontier=len(queue), failed_nodes=failed_nodes, walls_distinct=len(walls_seen),
        wall_instances_processed=sum(wall_inst.values()), wall_instances_skipped=skipped_total,
        label_skipped={str(k): v for k, v in label_skipped.items()}, htypes=len(htypes),
        level_sizes=sorted(level_hist.items()),
        mult_hist=sorted((int(k), v) for k, v in mult_hist.items()),
        viol_hist=dict(viol_hist), viol_examples=viol_examples[:20],
        drops_by_valw=dict(drops_tot),
        label_instances={str(k): dict(sorted(v.items())) for k, v in label_inst.items()},
        label_distinct={str(k): dict(sorted(v.items())) for k, v in label_distinct.items()},
        label_spec_distinct={str(k): dict(sorted(v.items())) for k, v in label_spec_distinct.items()},
        label_ncand={str(k): dict(sorted(v.items())) for k, v in label_ncand.items()},
        unbalanced_instances=n_unbal, unbalanced_spec_instances=n_unbal_spec, anomalous_instances=n_anom_instances,
        wall_signature_mismatch=sig_mismatch,
        timing={k: round(v, 3) for k, v in tm_tot.items()}, counters=dict(cnt_tot),
        hcount_per_type=sorted(hcount.values()),
    )
    with open(sumpath, "w") as f:
        json.dump(summary, f, indent=1)
    anomf.close()
    log.close()
    if db is not None:
        db.close()
        sz = os.path.getsize(dbpath)
        print("db size", sz, "bytes")


if __name__ == "__main__":
    main()
