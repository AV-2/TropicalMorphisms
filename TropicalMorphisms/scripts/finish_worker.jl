# Finish worker: complete types by exploring outward from
# what is known (finish_target!), stopping when the volume reaches Cat_{g/2}.
#
#   julia --project=TropicalMorphisms TropicalMorphisms/scripts/finish_worker.jl --dir shards [--mode leverage|radial]
#         [--max-minutes 20]
#
# leverage (default): one target — the stalled P2/P3 target with the most volume found (ties: most complete
#   neighbours) without pending export jobs; then exit.
# radial: types in order of distance from the caterpillar of loops (ties: most complete neighbours), each
#   seeded with the full fibre over a random point (a type without a shard gets one, policy 'R'), until the
#   time budget is used up; growth outward from the caterpillar, meeting the rest in the middle.
# While a type is finished its status is 'finishing'; when its volume reaches Cat it goes back to 'deriving'
# and the transfer supervisor's next certification pass certifies it. Exit codes: 0 done (or budget used up),
# 3 nothing to finish, 4 stopped (control/stop_all or stop_<pid>; the type goes back to 'partial' and keeps
# its progress).
#
# --rust BIN: the exploration (finish_target!) runs in the Rust worker BIN (rust/tm,
# `tm-worker finish-shard`, private wall cache, same tables); claiming, fibre seeds and the hand-back stay here.
# The supervisor passes it when DIR/control/rust_finisher holds the path of tm-worker.
using TropicalMorphisms, Random

opts = Dict(ARGS[i] => ARGS[i+1] for i in 1:2:length(ARGS)-1)
dir = abspath(opts["--dir"])
TropicalMorphisms.set_gc_control!(joinpath(dir, "control", "gc"))   # the GC policy file (fibre.jl)
mode = get(opts, "--mode", "leverage")
budget = 60 * parse(Float64, get(opts, "--max-minutes", "20"))
rust = get(opts, "--rust", "")
slot = parse(Int, get(opts, "--slot", "0"))   # the supervisor's finisher slot (DIR/control/finish_max_gb_<slot>)
stamp() = Libc.strftime("%H:%M:%S", time())
TropicalMorphisms.should_stop(dir) && exit(4)

"""Run finish_target! on a claimed type and hand it back; returns the finisher's status."""
function finish(c, seeds_fn)
    r = nothing
    try
        for attempt in 1:3
            seeds = seeds_fn()
            r = isempty(rust) ? finish_target!(dir, c.shard; seed=Int(getpid()) + attempt, shared_cache=false, seeds=seeds) :
                finish_target_rust(rust, dir, c.shard; seed=Int(getpid()) + attempt, seeds=seeds)
            # explored everything reachable and still short: another fibre (radial mode) may reach the rest
            (r.status == :exhausted && !isempty(seeds)) || break
        end
    catch e
        TropicalMorphisms.stop_helpers!(dir, c.type)
        end_finish!(dir, c.type, c.shard, :stopped)
        rethrow()
    end
    # helpers on this type stop before the type is handed back
    TropicalMorphisms.stop_helpers!(dir, c.type)
    st = end_finish!(dir, c.type, c.shard, r.status)
    println("$(stamp()) type $(c.type): $(r.status) → status '$st'",
        r.status == :error ? "  ANOMALY: volume above Cat" : r.status == :exhausted ? "  (needs a fibre seed)" : "")
    flush(stdout)
    return r.status
end

if mode == "radial"
    tg = open_typegraph(dir)
    dist = caterpillar_distances(tg)
    close(tg)
    rng = Random.Xoshiro(getpid())
    t0 = time(); ndone = 0
    while time() - t0 < budget && !TropicalMorphisms.should_stop(dir)
        cr = claim_radial!(dir; dist=dist)
        if cr === nothing
            println("$(stamp()) no type to finish")
            exit(ndone == 0 ? 3 : 0)
        end
        println("$(stamp()) radial: type $(cr.type) (shard $(cr.shard)), $(cr.dist) flips from the caterpillar, $(cr.known) complete neighbours")
        flush(stdout)
        finish(cr, () -> fibre_seed_points(dir, cr.type; rng=rng)) == :stopped && exit(4)
        global ndone += 1
    end
    exit(TropicalMorphisms.should_stop(dir) ? 4 : 0)
else
    c = claim_finish!(dir; slot=slot)
    if c === nothing
        println("$(stamp()) no target to finish")
        exit(3)
    end
    println("$(stamp()) finishing type $(c.type) (shard $(c.shard)) from $(round(100 * c.volume, digits=4)) % of the volume")
    flush(stdout)
    exit(finish(c, () -> ()) == :stopped ? 4 : 0)
end
