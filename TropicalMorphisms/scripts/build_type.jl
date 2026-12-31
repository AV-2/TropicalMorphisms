# Build one genus-8 type on this machine: a shard for the type; transfer from
# every complete neighbour type whose shard is on this machine's disk (transfer_into!);
# then the full fibre over a random point lifted from the caterpillar as seed and the
# finisher's exploration (finish_target!) until the volume reaches Cat_{g/2} = 14, and the certificate.
# Every 10 minutes the finisher pauses if new complete neighbours have appeared on this disk (another build
# completed, or a restore from an archive): their transfer runs, then the finisher continues.
#
#   julia --project=TropicalMorphisms TropicalMorphisms/scripts/build_type.jl --dir shards --type T [--policy X] [--check-sources 600]
#
# Needs shards/typegraph.sqlite (the static type graph, `build_typegraph!`). Prints one line
#   RESULT type=T shard=S status=complete chambers=N method=volume/X
# and exits 0 (complete), 4 (stopped: control/stop_all or stop_<pid>; the progress stays in the shard and a
# second run continues), 2 (stuck: three fibres explored without reaching the volume), 3 (--finish-only and no
# shard here) or 1 (error).
#
# --rust BIN: the export jobs and the finisher run in the Rust worker BIN (rust/tm, tm-worker;
# the same tables); the finisher in rounds of --check-sources seconds, between which new sources are looked for.
#
# --finish-only 1 (another machine transfers, this one
# finishes): the type's shard is a seed, a partial shard from another machine catalogued here by the worker; no
# transfer and no look for new sources, only the finisher (a fibre seed first, as always) to the volume and the
# certificate. A type with no shard on this disk is not started (exit 3): never a new shard built from nothing.
using TropicalMorphisms, Random

opts = Dict(ARGS[i] => ARGS[i+1] for i in 1:2:length(ARGS)-1)
dir = abspath(opts["--dir"]); t = parse(Int, opts["--type"]); policy = get(opts, "--policy", "X")
TropicalMorphisms.set_gc_control!(joinpath(dir, "control", "gc"))   # the GC policy file (fibre.jl)
const CHECK_SOURCES = parse(Float64, get(opts, "--check-sources", "600"))   # seconds between looks for new sources
const RUST = get(opts, "--rust", "")
const FINISH_ONLY = get(opts, "--finish-only", "0") == "1"
stopped() = TropicalMorphisms.should_stop(dir)
stopped() && exit(4)
tg = open_typegraph(dir)
if FINISH_ONLY && !haskey(TropicalMorphisms.catalog_types(dir, tg, 5), t)
    println("finish-only: type $t has no shard on this disk (no seed catalogued): not started"); flush(stdout)
    exit(3)
end
sid = TropicalMorphisms.with_transaction(() -> TropicalMorphisms.ensure_target!(dir, tg, t, policy, 0, 5), tg)
close(tg)

function transfer!()
    tr = isempty(RUST) ? transfer_into!(dir, t) : transfer_into!(dir, t; runner=jid -> run_export_job_rust(RUST, dir, jid))
    println("transfer: $(tr.sources) source(s), $(tr.jobs) job(s) run, $(tr.inserted) chambers inserted, ",
        "$(round(tr.seconds / 60, digits=1)) min, $(tr.status)")
    flush(stdout)
    return tr.status
end

if !FINISH_ONLY && transfer!() == :stopped
    st = end_finish!(dir, t, sid, :stopped)
    println("RESULT type=$t shard=$sid status=$st chambers=0 method=volume/$policy")
    exit(4)
end
rng = Random.Xoshiro(Int(getpid()) + t)
last_check = Ref(time())
# the finisher also stops (to transfer) when new sources have appeared
function pause_for_sources()
    (FINISH_ONLY || time() - last_check[] < CHECK_SOURCES) && return false
    last_check[] = time()
    return !isempty(new_transfer_sources(dir, t))
end
r = nothing; attempt = 1; seeds = fibre_seed_points(dir, t; rng=rng); found = 0
while true
    if isempty(RUST)
        global r = finish_target!(dir, sid; seed=Int(getpid()) + attempt, shared_cache=false, seeds=seeds,
                                  stop=() -> stopped() || pause_for_sources())
    else
        # rounds of CHECK_SOURCES seconds; a round that ends without new sources is followed by the next one
        global r = finish_target_rust(RUST, dir, sid; seed=Int(getpid()) + attempt, seeds=seeds, max_seconds=CHECK_SOURCES)
        if r.status == :stopped && !stopped() && (FINISH_ONLY || isempty(new_transfer_sources(dir, t)))
            global found += r.found; global seeds = ()
            continue
        end
    end
    global found += r.found; global seeds = ()
    if r.status == :stopped && !stopped()
        println("new transfer sources on this disk: $(join(new_transfer_sources(dir, t), ", "))"); flush(stdout)
        transfer!() == :stopped && break
        continue
    end
    if r.status == :exhausted && attempt < 3     # explored all it could reach and short of the volume: another fibre
        global attempt += 1; global seeds = fibre_seed_points(dir, t; rng=rng)
        continue
    end
    break
end
status = r.status == :stopped || stopped() ? :stopped : r.status
st = end_finish!(dir, t, sid, status)
println("RESULT type=$t shard=$sid status=$st chambers=$found method=volume/$policy")
exit(st == "complete" ? 0 : status == :stopped ? 4 : st == "stuck" ? 2 : 1)
