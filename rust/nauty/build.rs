// Builds the vendored nauty 2.8.9 together with the Rust program, tuned for the machine that
// compiles it.
//
// 1. Copy vendor/nauty2_8_9 to OUT_DIR and run its configure there. configure generates nauty.h
//    for this machine (popcount, lzcnt, TLS) and picks the compiler flags. NAUTY_BUILD chooses:
//      generic (default): --enable-generic --disable-popcnt, as nauty_jll is built: -O4
//      popcnt:            --enable-generic: -O4 -mpopcnt, hardware popcount
//      native:            configure's own choice: -O4 -mpopcnt -march=native
//    On an AMD Zen 5 processor native was 0.84-0.89x generic on X(phi) with densenauty, so
//    generic is the default.
//    NAUTY_EXTRA_CFLAGS is appended to configure's flags (experiments).
// 2. Compile the library sources that libnautyTL uses for densenauty, sparsenauty and Traces,
//    with configure's flags and the defines of nauty's makefile (USE_TLS; WORDSIZE=64 except for
//    naurng.c and traces.c, which the makefile compiles once for all word sizes), plus shim/tmshim.c.
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const CORE: &[&str] = &["nauty.c", "nautil.c", "nausparse.c", "naugraph.c", "schreier.c"];
const SHARED: &[&str] = &["naurng.c", "traces.c"];

fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
    }
}

fn main() {
    let manifest = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let vendor = manifest.join("vendor").join("nauty2_8_9");
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let src = out.join("nauty2_8_9");
    println!("cargo:rerun-if-changed=vendor");
    println!("cargo:rerun-if-changed=shim/tmshim.c");
    println!("cargo:rerun-if-env-changed=NAUTY_BUILD");
    println!("cargo:rerun-if-env-changed=NAUTY_EXTRA_CFLAGS");
    println!("cargo:rerun-if-env-changed=CC");

    let _ = fs::remove_dir_all(&src);
    copy_dir(&vendor, &src);
    let mode = env::var("NAUTY_BUILD").unwrap_or_else(|_| "generic".into());
    let args: &[&str] = match mode.as_str() {
        "generic" => &["--enable-generic", "--disable-popcnt"],
        "popcnt" => &["--enable-generic"],
        "native" => &[],
        m => panic!("NAUTY_BUILD={m}: expected generic, popcnt or native"),
    };
    let mut cfg = Command::new("sh");
    cfg.arg("./configure").args(args).current_dir(&src);
    let res = cfg.output().expect("cannot run nauty's configure (needs sh and a C compiler)");
    fs::write(out.join("configure.log"), [&res.stdout[..], &res.stderr[..]].concat()).unwrap();
    assert!(res.status.success(), "nauty's configure failed: see {}", out.join("configure.log").display());

    // configure's choice of flags: the CFLAGS line of the generated makefile
    let makefile = fs::read_to_string(src.join("makefile")).unwrap();
    let mut cflags: Vec<String> = makefile
        .lines()
        .find_map(|l| l.strip_prefix("CFLAGS="))
        .expect("no CFLAGS line in nauty's makefile")
        .split_whitespace()
        .map(String::from)
        .collect();
    if let Ok(extra) = env::var("NAUTY_EXTRA_CFLAGS") {
        cflags.extend(extra.split_whitespace().map(String::from));
    }
    println!("cargo:rustc-env=NAUTY_CFLAGS={}", cflags.join(" "));
    println!("cargo:rustc-env=NAUTY_BUILD={mode}");

    let new_build = |wordsize: bool| {
        let mut b = cc::Build::new();
        b.include(&src).define("USE_TLS", None).warnings(false).opt_level(3);
        if wordsize {
            b.define("WORDSIZE", "64");
        }
        for f in &cflags {
            b.flag(f);
        }
        b
    };
    // one archive: traces.c and the core files call each other
    let mut shared = new_build(false);
    for f in SHARED {
        shared.file(src.join(f));
    }
    let objects = shared.compile_intermediates();
    let mut core = new_build(true);
    for f in CORE {
        core.file(src.join(f));
    }
    core.file(manifest.join("shim").join("tmshim.c"));
    core.objects(objects);
    core.compile("nautytm");
}
