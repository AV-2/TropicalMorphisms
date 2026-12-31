# How to run the programs

| folder | content |
|---|---|
| `rust/` | the programs behind most of the results: genus 4 and 6 in one run, the volume test, the worker for genus 8 |
| `TropicalMorphisms/` | the Julia package (first used for genus 8, and still needed to organize it) |
| `prototypes/deformation_bfs/` | the first version, in Python |
| `prototypes/bruteforce_g4/` | an exhaustive search in genus 4, in Python |

Everything was run on Linux. Words used in the programs and in their comments: a *chamber* is a full-dimensional morphism, a *wall* a limit of one in codimension 1, a *type* a trivalent graph, and a *shard* the database with the morphisms over one type.

## Genus 4 and 6
Needed: Rust 1.85 or newer, a C compiler and `sh` (for nauty's `configure`). nauty 2.8.9 is included; the first build downloads the Rust packages listed in `Cargo.lock`.

    cd rust
    cargo build --release
    target/release/tm-enumerate 4 --volume
    target/release/tm-enumerate 6 --threads 12 --volume

Expected:

| genus | classes | multiplicities | types | walls | volume test |
|---|---|---|---|---|---|
| 4 | 144 | 1: 140, 2: 4 | 17 | 474 | 17 of 17 pass, sum 2 |
| 6 | 651,495 | 1: 644,791, 2: 6,691, 4: 13 | 388 | 4,135,587 | 388 of 388 pass, sum 5 |

Genus 4 takes a fraction of a second, genus 6 about 45 seconds on a free laptop with 12 threads. `cargo test --release` runs the tests of the library.

`tm-cases` does the same with a choice of the method. `--engine general` tries every way to continue across a wall; `--engine cases` uses the case analysis of Part I and Part II; `--engine both` compares the two at every wall:

    target/release/tm-cases 6 --engine both

## The volume test
For a trivalent graph H, the sum of Lemma 6.1 of Part II over a list of pairwise different morphisms is the Catalan number (2, 5, 14 in genus 4, 6, 8) if and only if the list is complete. `--volume` computes this sum with an error far below the
smallest possible term. For genus 8, `tm-volume` did it for the original files. For the published lists, use the script `read_example.py` that comes with them; it shares no code with these programs.

## One graph of genus 8
Needed: Julia 1.13 (`TropicalMorphisms/Manifest.toml` fixes the versions of the packages). In the main folder:

    julia --project=TropicalMorphisms -e 'using Pkg; Pkg.instantiate()'
    mkdir -p shards && echo 2 > shards/DIGEST_VERSION
    julia --project=TropicalMorphisms -e 'using TropicalMorphisms, Serialization;
        build_typegraph!("shards", deserialize("TropicalMorphisms/data/types_g8.jls"), 8)'
    julia --project=TropicalMorphisms TropicalMorphisms/scripts/build_type.jl --dir shards --type 2152 --rust rust/target/release/tm-worker

The third command prepares the list of the 21,096 trivalent graphs and their neighbours (some minutes). The last one starts from the fibre over a random point, crosses walls until the volume is 14, and should end with
`status=complete chambers=13092`. Type 2152 is a small one; the average is 1.15 million morphisms. The numbers of the types are those of the published lists. The package looks for the
version of the canonical forms in `shards/DIGEST_VERSION`; for a folder with another name, set the environment variable `TM_DIGEST_VERSION=2`.

## All of genus 8
This took about a month on two laptops. The programs are here to document how the lists were made, not as a package that repeats the run: `scripts/derive_supervisor.jl` plans the work, starts `tm-worker` (or `derive_worker.jl` and `finish_worker.jl`)
and certifies complete types; on the second machine `build_type.jl` made one type at a time. The programs that divided the work between the machines and made backups are not included. Comments speak of them where they matter.

## Tests in Julia and Python
    julia --project=TropicalMorphisms -e 'include("TropicalMorphisms/test/runtests.jl")'

The Python programs have their own descriptions in `prototypes/`. They need `pynauty`, `python-flint`, `numpy` and `networkx`.

## Rust against Julia
`scripts/export_deform_fixtures.jl` writes the results of the Julia version for a sample of morphisms, and `tm-deform-check` compares them with those of the Rust version, digest by digest. The sample comes from the databases written by
`scripts/wall_census.jl` (genus 4 and 6) or from shards of genus 8.

## Licences
The programs are under the GNU General Public License, version 3 (`LICENSE`). `rust/nauty/vendor/nauty2_8_9` holds the parts of nauty and Traces 2.8.9 that are used, unchanged, copyright Brendan McKay and Adolfo Piperno, under the Apache License 2.0
(see `COPYRIGHT` and `LICENSE-2.0.txt` there).
