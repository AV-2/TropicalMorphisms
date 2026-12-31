# Derive worker: runs export jobs from <dir>/typegraph.sqlite (see src/derive.jl) until none is
# pending, a stop file appears, or its budget is used up; then it exits and the supervisor starts a
# fresh process (memory cannot accumulate).
#
#   julia --project=TropicalMorphisms TropicalMorphisms/scripts/derive_worker.jl --dir SHARDS \
#         [--max-chambers 150000] [--max-minutes 20] [--lane 0|1]
#
# Exit codes: 0 budget used up, 3 no pending job, 4 stopped (control/stop_all or stop_<pid>).
# An interrupted job goes back to 'pending'; running it again is harmless (chambers already inserted
# are skipped and their weights are not counted twice).
using TropicalMorphisms, SQLite, DBInterface
const TM = TropicalMorphisms

opts = Dict{String,String}()
for i in 1:2:length(ARGS)
    opts[lstrip(ARGS[i], '-')] = ARGS[i+1]
end
dir = abspath(opts["dir"])
TropicalMorphisms.set_gc_control!(joinpath(dir, "control", "gc"))   # the GC policy file (fibre.jl)
maxc = parse(Int, get(opts, "max-chambers", "150000"))
maxm = parse(Float64, get(opts, "max-minutes", "20"))
lane = parse(Int, get(opts, "lane", "0"))     # preferred lane: 0 one-shot exports, 1 incremental
stamp() = Libc.strftime("%H:%M:%S", time())
logline(s) = (println(stamp(), " ", s); flush(stdout))

t0 = time()
total = 0
logline("derive worker $(getpid()) started (lane $lane, budget $maxc chambers or $maxm min)")
while true
    TM.should_stop(dir) && (logline("stopped"); exit(4))
    tg = open_typegraph(dir)
    jid = claim_job!(tg; lane)
    close(tg)
    jid === nothing && (logline("no pending job"); exit(3))
    st = run_export_job(dir, jid; stop=() -> TM.should_stop(dir))
    tg = open_typegraph(dir)
    DBInterface.execute(tg, """UPDATE job SET status=?, worker=?, finished=?, scanned=?, walls=?, found=?, inserted=?,
        cpu=?, anomalies=? WHERE id=?""", (st.complete ? "done" : "pending", st.complete ? getpid() : nothing, time(),
        st.scanned, st.walls, st.found, st.inserted, st.seconds, st.anomalies, jid))
    close(tg)
    logline("job $jid: $(st.scanned) source chambers, $(st.walls) walls, $(st.found) target chambers found, " *
            "$(st.inserted) new, $(round(st.seconds, digits=1)) s ($(round(1000 * st.seconds / max(1, st.inserted), digits=2)) ms per new chamber)" *
            (st.complete ? "" : " — interrupted, back to pending"))
    global total += st.scanned
    st.complete || exit(4)
    (total >= maxc || time() - t0 > 60maxm) && (logline("budget used up"); exit(0))
end
