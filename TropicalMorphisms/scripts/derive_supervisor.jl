# Derive supervisor (see src/derive.jl; Part II, Section 6.1). It ran the census of genus 8 on the first of two
# machines; on the second one, whole types were built one at a time with build_type.jl.
# The program that archives complete types (tools/archive_shard.py) is not included: use --archive 0.
#
# Every minute: plan export jobs for complete types that have not exported yet, certify targets by
# volume (a certified target becomes a source in the next round) and start the archiver for one
# certified type. Between those passes: keep WORKERS derive workers busy while jobs are pending.
# Guards: pause the newest worker at Tctl ≥ TMAX, resume below TRESUME. Disk: when the disk's
# free space falls below --min-free-gb (default 40), or (optional, --diskmax-gb > 0) the shard files' total size
# reaches DISKMAX, no new worker or finisher starts (the running ones end within their 20 minutes) and
# control/disk_full is written; planning, certification, archiving and backup go on, and work
# resumes by itself once the free space is back above --resume-free-gb (default 60) and the files are below
# DISKMAX − --disk-resume-gb (default 20). Free space, not file sizes: complete shards are stored compressed, and a
# compressed file keeps its apparent size.
#
#   julia --project=TropicalMorphisms TropicalMorphisms/scripts/derive_supervisor.jl --dir shards \
#         [--workers 6] [--total 10] [--chunk 40000] [--tmax 75] [--tresume 68] [--min-free-gb 40] [--resume-free-gb 60]
#         [--diskmax-gb 0] [--disk-resume-gb 20]
#         [--memmax 3G] [--archive 1]
#         [--incremental 1] [--seed-explored 1] [--maxcore 40] [--finishers 0] [--radial 0] [--lanes 0,2,0,1,0,2,1]
#
# Lanes of the transfer slots: by default slot 2 prefers the bridgeless core (lane 2), other even slots
# incremental exports (lane 1), odd slots one-shot exports (lane 0); --lanes gives the lane of each slot
# (repeated cyclically). --maxcore: pending-job budget of lane 2. --finishers N: N slots running
# finish_worker.jl (finish the stalled target closest to completion by exploring outward from its gap);
# they count against the budget like explorers. --radial R: the first R of them run in
# radial mode (types in order of distance from the caterpillar of loops, each seeded with a fibre).
#
# --workers is the minimum number of transfer workers; while exploration workers (shard_worker.jl) run on the
# machine, it runs max(workers, total - explorers), so a core freed by a finished exploration is used.
# Ends when control/stop_all (everything) or control/stop_derive (only this supervisor) exists and its
# workers, the archiver and the measurement have finished.
using TropicalMorphisms, SQLite, DBInterface, Dates
const TM = TropicalMorphisms

const PROJECT = normpath(joinpath(@__DIR__, ".."))
const ROOT = normpath(joinpath(PROJECT, ".."))
const JULIA = joinpath(homedir(), ".juliaup", "bin", "julia")
opts = Dict{String,String}()
for i in 1:2:length(ARGS)
    opts[lstrip(ARGS[i], '-')] = ARGS[i+1]
end
const DIR = abspath(opts["dir"])
const NW = parse(Int, get(opts, "workers", "6"))          # minimum number of transfer workers
const TOTAL = parse(Int, get(opts, "total", "10"))       # worker budget of the machine (physical cores)
const CHUNK = parse(Int, get(opts, "chunk", "40000"))
const TMAX = parse(Float64, get(opts, "tmax", "75"))
const TRESUME = parse(Float64, get(opts, "tresume", "68"))
# The thermal limit can be changed while running: DIR/control/tmax holds a number (°C), or
# "off" (no thermal pauses; the processor still protects itself near 100 °C). Workers resume below the limit
# minus (TMAX − TRESUME). Without the file: --tmax / --tresume.
function thermal_limits()
    f = joinpath(DIR, "control", "tmax")
    isfile(f) || return TMAX, TRESUME
    v = strip(read(f, String))
    t = lowercase(v) == "off" ? Inf : something(tryparse(Float64, v), TMAX)
    return t, t - (TMAX - TRESUME)
end
# write batching of the Rust transfer workers: commit every FLUSH_EVERY source chambers (tm-worker's
# default 200), and TM_WAL_AUTOCHECKPOINT pages per checkpoint for every shard they open (unset: SQLite's 1000)
const FLUSH_EVERY = get(opts, "flush-every", "200")
haskey(opts, "wal-autocheckpoint") && (ENV["TM_WAL_AUTOCHECKPOINT"] = opts["wal-autocheckpoint"])
const DISKMAX = parse(Float64, get(opts, "diskmax-gb", "0")) * 1e9           # 0: no cap on the files' total size
const MINFREE = parse(Float64, get(opts, "min-free-gb", "40")) * 1e9
const RESUMEFREE = parse(Float64, get(opts, "resume-free-gb", "60")) * 1e9
const DISKRESUME = DISKMAX - parse(Float64, get(opts, "disk-resume-gb", "20")) * 1e9
const MEMMAX = get(opts, "memmax", "3G")
const ARCHIVE = get(opts, "archive", "1") == "1"
const INCREMENTAL = get(opts, "incremental", "1") == "1"   # P3: incremental exports from partial sources
const SEED_EXPLORED = get(opts, "seed-explored", "1") == "1"   # bridgeless neighbours of explored shards become targets
const LOGDIR = abspath(get(opts, "logdir", joinpath(ROOT, "logs")))
const MAXCORE = parse(Int, get(opts, "maxcore", "40"))     # pending-job budget of lane 2 (bridgeless core)
const NF = parse(Int, get(opts, "finishers", "0"))         # finisher slots
const NRAD = parse(Int, get(opts, "radial", "0"))          # of which radial (the first NRAD slots)
const LANES = [parse(Int, x) for x in split(get(opts, "lanes", ""), ','; keepempty=false)]
lane_of(slot) = isempty(LANES) ? (slot == 2 ? 2 : slot % 2 == 0 ? 1 : 0) : LANES[(slot - 1) % length(LANES) + 1]
mkpath(joinpath(DIR, "control")); mkpath(LOGDIR)

logline(s) = (println("$(Dates.format(now(), "HH:MM:SS")) $s"); flush(stdout))

function tctl()
    # the processor's temperature: AMD k10temp (Tctl), or Intel coretemp ("Package id 0"); NaN if neither
    for h in readdir("/sys/class/hwmon"; join=true)
        isfile(joinpath(h, "name")) || continue
        name = strip(read(joinpath(h, "name"), String))
        if name == "k10temp"
            return parse(Int, strip(read(joinpath(h, "temp1_input"), String))) / 1000
        elseif name == "coretemp"
            for f in readdir(h)
                endswith(f, "_label") && strip(read(joinpath(h, f), String)) == "Package id 0" || continue
                return parse(Int, strip(read(joinpath(h, replace(f, "_label" => "_input")), String))) / 1000
            end
            isfile(joinpath(h, "temp1_input")) && return parse(Int, strip(read(joinpath(h, "temp1_input"), String))) / 1000
        end
    end
    return NaN
end

function disk_bytes(dir)
    total = 0
    for (root, _, files) in walkdir(dir), f in files
        total += filesize(joinpath(root, f))
    end
    return total
end

mutable struct DWorker
    slot::Int
    proc::Base.Process
    pid::Int
    started::Float64
    paused::Bool
end

# With a GC policy file (DIR/control/gc, see maybe_gc! in fibre.jl) the workers start without a heap-size hint:
# Julia 1.13's live-bytes estimate drifts upward with GMP numbers, and near the hint it collects almost
# constantly (25-48 % of the workers' time); the policy file then bounds memory instead.
heap_hint() = isfile(joinpath(DIR, "control", "gc")) ? String[] : ["--heap-size-hint=1500M"]

# The Rust worker (rust/tm, tm-worker): DIR/control/rust_worker holds the path of tm-worker for the
# transfer slots, DIR/control/rust_finisher for the finishers (finish_worker.jl --rust). Read at every start, so a
# slot switches at its next restart; without the file (or with a path that is not a file) the Julia worker runs.
function rust_bin(name)
    f = joinpath(DIR, "control", name)
    isfile(f) || return ""
    p = strip(read(f, String))
    return isfile(p) ? String(p) : ""
end

function spawn_worker(slot)
    log = joinpath(LOGDIR, "derive_$(slot)_$(Dates.format(now(), "HHMMSS")).log")
    rb = rust_bin("rust_worker")
    exe = isempty(rb) ? `$JULIA --project=$PROJECT $(heap_hint()) $(joinpath(PROJECT, "scripts", "derive_worker.jl"))` : `$rb derive`
    cmd = `systemd-run --user --scope -q -p MemoryMax=$MEMMAX -p MemorySwapMax=0
           $exe --dir $DIR --max-chambers 150000 --max-minutes 20 --lane $(lane_of(slot)) $(isempty(rb) ? String[] : ["--flush-every", FLUSH_EVERY])`
    p = run(pipeline(cmd; stdout=log, stderr=log); wait=false)
    w = DWorker(slot, p, getpid(p), time(), false)
    return w
end

function spawn_finisher(k)
    log = joinpath(LOGDIR, "finish_$(k)_$(Dates.format(now(), "HHMMSS")).log")
    rb = rust_bin("rust_finisher")
    cmd = `systemd-run --user --scope -q -p MemoryMax=$MEMMAX -p MemorySwapMax=0
           $JULIA --project=$PROJECT $(heap_hint()) $(joinpath(PROJECT, "scripts", "finish_worker.jl")) --dir $DIR
           --mode $(k <= NRAD ? "radial" : "leverage") --max-minutes 20 --slot $k $(isempty(rb) ? String[] : ["--rust", rb])`
    p = run(pipeline(cmd; stdout=log, stderr=log); wait=false)
    return DWorker(-k, p, getpid(p), time(), false)            # negative slot: a finisher
end

counts(tg, q) = Dict(String(r[1]) => Int(r[2]) for r in DBInterface.execute(tg, q))

"""Finisher processes running on this machine (finish_worker.jl), this supervisor's and any left by an earlier one."""
running_finishers() = something(tryparse(Int, strip(read(ignorestatus(`pgrep -fc "^[^ ]*julia[^ ]* .*finish_worker[.]jl"`), String))), 0)

"""Exploration workers running on this machine (shard_worker.jl processes)."""
explorers() = something(tryparse(Int, strip(read(ignorestatus(`pgrep -fc "^[^ ]*julia[^ ]* .*shard_worker[.]jl"`), String))), 0)

function next_to_archive()
    tg = open_typegraph(DIR)
    r = [(Int(x[1]), Int(x[2])) for x in DBInterface.execute(tg,
        "SELECT c.shard, c.type FROM cert c LEFT JOIN archive a ON a.shard = c.shard WHERE a.shard IS NULL ORDER BY c.t LIMIT 1")]
    close(tg)
    return isempty(r) ? nothing : r[1]
end

function next_to_measure()
    cat = SQLite.DB("file:$(joinpath(DIR, "catalog.sqlite"))?mode=ro")
    done = Set{Int}()
    tg = open_typegraph(DIR)
    for r in DBInterface.execute(tg, "SELECT shard FROM nwall_stats")
        push!(done, Int(r[1]))
    end
    close(tg)
    # the most recently completed first, then the backlog
    for r in DBInterface.execute(cat, "SELECT id, file FROM shard WHERE d=5 AND status='complete' ORDER BY coalesce(closed_at, 0) DESC")
        # (a live file deleted after archiving has its nwall_stats row already)
        Int(r[1]) in done || !isfile(joinpath(DIR, String(r[2]))) || return Int(r[1])
    end
    return nothing
end

workers = Union{Nothing,DWorker}[nothing for _ in 1:max(NW, TOTAL)]
finishers = Union{Nothing,DWorker}[nothing for _ in 1:NF]
fin_idle = zeros(NF)                          # a finisher slot that found nothing to do waits until then
# finishers left by an earlier supervisor count too: the transfer workers grow as they end
nf_budget() = max(NF, running_finishers())
nw_target = max(NW, TOTAL - explorers() - nf_budget())   # transfer workers wanted now: max(NW, TOTAL - explorers - finishers)
low_passes = 0
stop_requested = false
stopped_pids = Int[]
archiver = nothing
measurer = nothing
last_pass = 0.0
last_status = 0.0
last_change = 0.0
disk_full = false                             # at the disk cap: no new workers or finishers (control/disk_full)
rm(joinpath(DIR, "control", "disk_full"); force=true)
logline("write batching: flush every $FLUSH_EVERY source chambers, wal_autocheckpoint $(get(ENV, "TM_WAL_AUTOCHECKPOINT", "1000 (SQLite default)"))")
logline("derive supervisor started: at least $NW workers, budget $TOTAL with the explorers and $NF finisher(s) ($NRAD radial), chunks of $CHUNK source chambers, " *
        "lanes $(isempty(LANES) ? "by slot parity" : join(LANES, ",")), lane-2 budget $MAXCORE, archive $(ARCHIVE)")
while true
    # control/stop_derive stops only this supervisor and its workers (they finish their batch)
    stopping = isfile(joinpath(DIR, "control", "stop_all")) || isfile(joinpath(DIR, "control", "stop_derive"))
    if isfile(joinpath(DIR, "control", "stop_derive")) && !stop_requested
        for w in vcat(workers, finishers)
            w === nothing && continue
            touch(joinpath(DIR, "control", "stop_$(w.pid)"))
            push!(stopped_pids, w.pid)
        end
        global stop_requested = true
        logline("stop_derive: stopping the transfer workers")
    end
    T = tctl()
    live = [w for w in vcat(workers, finishers) if w !== nothing]
    # thermal guard
    if time() - last_change > 30
        tmax, tresume = thermal_limits()
        running = [w for w in live if !w.paused]
        paused = [w for w in live if w.paused]
        if T >= tmax && !isempty(running)
            w = running[argmax([x.started for x in running])]
            touch(joinpath(DIR, "control", "pause_$(w.pid)")); w.paused = true
            logline("Tctl $(T) °C ≥ $tmax: paused derive slot $(w.slot) (pid $(w.pid))")
            global last_change = time()
        elseif T < tresume && !isempty(paused)
            w = paused[1]
            rm(joinpath(DIR, "control", "pause_$(w.pid)"); force=true); w.paused = false
            logline("Tctl $(T) °C < $tresume: resumed derive slot $(w.slot) (pid $(w.pid))")
            global last_change = time()
        end
    end
    # planning, certification, archiving
    if !stopping && time() - last_pass > 60
        global last_pass = time()
        # more transfer workers only after a core has been free of exploration for 3 passes (a restart of the
        # explorers must not trigger it); fewer at once
        ne = explorers()
        nwt = max(NW, TOTAL - ne - nf_budget())
        global low_passes = nwt > nw_target ? low_passes + 1 : 0
        if nwt < nw_target || (nwt > nw_target && low_passes >= 3)
            logline("transfer workers: $nwt (exploration workers running: $ne)")
            global nw_target = nwt
            global low_passes = 0
        end
        try
            tg = open_typegraph(DIR); release_dead_jobs!(tg)
            reprioritize_exports!(tg; low_volume=isfile(joinpath(DIR, "control", "priority_low_volume"))); close(tg)
            NF > 0 && release_dead_finishers!(DIR)
            nj = plan_exports!(DIR; chunk=CHUNK)
            INCREMENTAL && SEED_EXPLORED && seed_explored_neighbours!(DIR)
            INCREMENTAL && plan_incremental!(DIR; chunk=CHUNK, maxcore=MAXCORE)
            nc = certify_targets!(DIR)
        catch e
            logline("ERROR in planning/certification: $(sprint(showerror, e))")
        end
        if ARCHIVE && (archiver === nothing || process_exited(archiver))
            x = next_to_archive()
            if x !== nothing
                alog = joinpath(LOGDIR, "archive.log")
                # own memory-capped scope: an archiver that runs out of memory must not take this supervisor with it
                global archiver = run(pipeline(`systemd-run --user --scope -q -p MemoryMax=2G -p MemorySwapMax=0
                    python3 $(joinpath(ROOT, "tools", "archive_shard.py")) --dir $DIR $(x[1])`;
                    stdout=alog, stderr=alog, append=true); wait=false)
            end
        end
    end
    # walls on boundary faces of finished shards (one at a time)
    if !stopping && (measurer === nothing || process_exited(measurer))
        x = next_to_measure()
        if x !== nothing
            mlog = joinpath(LOGDIR, "boundary_walls.log")
            global measurer = run(pipeline(`systemd-run --user --scope -q -p MemoryMax=3G -p MemorySwapMax=0
                $JULIA --project=$PROJECT --heap-size-hint=1500M $(joinpath(PROJECT, "scripts", "boundary_walls.jl")) --dir $DIR $x`;
                stdout=mlog, stderr=mlog, append=true); wait=false)
        end
    end
    # status and disk guard
    if time() - last_status > 60
        global last_status = time()
        tg = open_typegraph(DIR)
        js = counts(tg, "SELECT status, count(*) FROM job GROUP BY status")
        ts = counts(tg, "SELECT status, count(*) FROM target GROUP BY status")
        na = only([Int(r[1]) for r in DBInterface.execute(tg, "SELECT count(*) FROM archive")])
        close(tg)
        b = disk_bytes(DIR)
        logline("status: Tctl $(T) °C, disk $(round(b / 1e9, digits=2)) GB ($(round(diskstat(DIR).available / 1e9, digits=1)) GB free), jobs $(js), targets $(ts), archived $na, " *
                "workers $(count(!isnothing, workers)) of $nw_target, finishers $(count(!isnothing, finishers)) of $NF" *
                "$(any(w -> w !== nothing && w.paused, vcat(workers, finishers)) ? " (some paused)" : "")" *
                "$(disk_full ? " (disk cap: no new work)" : "")")
        fr = diskstat(DIR).available
        over = fr < MINFREE || (DISKMAX > 0 && b >= DISKMAX)
        if over && !disk_full
            global disk_full = true
            touch(joinpath(DIR, "control", "disk_full"))
            logline("disk: $(round(fr / 1e9, digits=1)) GB free (floor $(MINFREE / 1e9)), files $(round(b / 1e9, digits=1)) GB" *
                    "$(DISKMAX > 0 ? " (cap $(DISKMAX / 1e9))" : ""): no new workers or finishers (the running ones end within " *
                    "20 minutes); planning, certification, archiving, the Drive backup and pruning go on; work resumes above " *
                    "$(RESUMEFREE / 1e9) GB free")
        elseif disk_full && fr >= RESUMEFREE && (DISKMAX <= 0 || b < DISKRESUME)
            global disk_full = false
            rm(joinpath(DIR, "control", "disk_full"); force=true)
            logline("disk: $(round(fr / 1e9, digits=1)) GB free, files $(round(b / 1e9, digits=1)) GB: resuming new work")
        end
    end
    # finished workers
    for (k, w) in enumerate(workers)
        w === nothing && continue
        process_running(w.proc) && continue
        rm(joinpath(DIR, "control", "pause_$(w.pid)"); force=true)
        code = w.proc.termsignal != 0 ? 128 + w.proc.termsignal : w.proc.exitcode
        code in (0, 3, 4) || logline("derive slot $(w.slot) (pid $(w.pid)) exited with code $code" *
            (w.proc.termsignal != 0 ? " (killed by signal $(w.proc.termsignal): crash)" : ""))
        workers[k] = nothing
    end
    # finished finishers (exit 3: nothing to finish now → that slot waits 10 minutes)
    for (k, w) in enumerate(finishers)
        w === nothing && continue
        process_running(w.proc) && continue
        rm(joinpath(DIR, "control", "pause_$(w.pid)"); force=true)
        code = w.proc.termsignal != 0 ? 128 + w.proc.termsignal : w.proc.exitcode
        code == 3 && (fin_idle[k] = time() + 600)
        # a crash waits 5 minutes, so that a broken finisher cannot turn into a restart loop
        code in (0, 3, 4) || (fin_idle[k] = time() + 300)
        code in (0, 3, 4) || logline("finisher $k (pid $(w.pid)) exited with code $code" *
            (w.proc.termsignal != 0 ? " (killed by signal $(w.proc.termsignal): crash)" : "") * "; slot waits 5 minutes")
        finishers[k] = nothing
    end
    if !stopping && !disk_full
        # finishers of an earlier supervisor that still run, to finish their type, take slots too,
        # so that the machine runs at most NF finishers in all
        nrun = running_finishers()
        for k in 1:NF
            nrun >= NF && break
            finishers[k] === nothing && time() >= fin_idle[k] && (finishers[k] = spawn_finisher(k); nrun += 1)
        end
    end
    # start workers while jobs are pending (not at the disk cap)
    if !stopping && !disk_full
        tg = open_typegraph(DIR)
        pending = only([Int(r[1]) for r in DBInterface.execute(tg, "SELECT count(*) FROM job WHERE status='pending'")])
        close(tg)
        free = [k for k in 1:nw_target if workers[k] === nothing]
        for k in free[1:min(length(free), pending)]
            workers[k] = spawn_worker(k)
        end
    end
    if stopping && all(isnothing, workers) && all(isnothing, finishers) && (archiver === nothing || process_exited(archiver)) &&
       (measurer === nothing || process_exited(measurer))
        foreach(p -> rm(joinpath(DIR, "control", "stop_$p"); force=true), stopped_pids)
        rm(joinpath(DIR, "control", "stop_derive"); force=true)
        logline("stopped: all derive workers finished")
        break
    end
    sleep(5)
end
