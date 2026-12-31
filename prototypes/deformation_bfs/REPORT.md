# First version, in Python: crossing walls in genus 4 and 6

Written on 1 October 2026. The Rust programs are about ten times faster and give the same counts; the times in the paper are theirs. FD means full-dimensional.

To run it: `python bfs.py 4` (a second), `python bfs.py 6 --workers 12` (about nine minutes and 1 GB of disk).

## What it does

Starting from the caterpillar-of-loops morphisms, it repeatedly applies the deformation step to every edge of every discovered full-dimensional (FD) morphism and deduplicates by canonical form. The deformation step contracts an edge t of T to a wall φ₀, then regrows w₀ in every possible way and keeps det A ≠ 0. Part II says TM is connected through codimension 1, so this reaches all of FD_g.

## Final results

| | g = 4 | g = 6 |
|---|---|---|
| FD classes | **144** (17 of 17 H types) | **651,495** (388 of 388 H types) |
| distinct walls | 474 | 4,135,587 |
| genus-drop edges | 136 (all val(w₀)=1) | 536,069 (all val(w₀)=1) |
| \|Mult\| histogram | 1: 140, 2: 4 | 1: 644,791, 2: 6,691, 4: 13 (no 3, no 5) |
| fibre-sum check | N(y) = 2 on all 17 H | N(y) = 5 on 20 random H (\|P(H)\| 2–128, 38–5,491 FD per H) |
| unbalanced walls (multiset rule) | 0 | 0 |
| violations of published FD properties | 0 | 0 |
| run time | ~1 s | 508 s on 12 workers (~1,400 nodes/s) |

g = 4 agrees with the independent brute-force census (`../bruteforce_g4/README.md`): 144 classes in both.

## Method

1. **Literal regrowth is incomplete.** Fixing M₀'s sheet labels and enumerating partitions above u, v, t₁ misses regrowths that need a branch swap. A literal BFS reaches only 130 of the 144 g = 4 classes. Example: a valency-3 non-trivalent wall of the (+,+,−,−) seed has 1 cone under literal regrowth, where Part II gives 3.
   **Fix:** sheet-free regrowth (`blowup.py`). Each vertex of G₀ over w₀ becomes a weighted bipartite tree, and the non-dangling edges are re-attached. Verification:
   - it equals an unpruned brute force over all branch relabellings on all 474 g = 4 walls and 82 stratified g = 6 walls (plus 40 earlier);
   - pruned and unpruned enumeration agree on the full g = 4 BFS (4 variants), on 1,258 g = 6 walls and on 538 g = 8 walls;
   - every processed wall regrows the original morphism.
2. **Cones adjacent to a wall form a multiset.** Regrowths with different splits S|S′ can share the same (type, new column) and are still different fibre points. A chamber is identified by (split, type, column), refined by a relative canonical form. Under this rule every wall balances. Counting (type, column) once instead gives false imbalances: 9 instances at g = 4 and 4,059 at g = 6, all at val(w₀)=4 trivalent walls.
3. **Seeds.** There are C_{g/2} ballot sequences, but only 2, 4, 10, 26 non-isomorphic seeds at g = 4, 6, 8, 10, because s and its reverse give isomorphic morphisms. Exactly 4 FD₆ classes have H = caterpillar of loops.
4. **Canonical form.** The BFS uses a reduced form (T plus the 2-core of G), which is valid under dangling-no-glue and about 2× cheaper (0.63 vs 1.33 ms at g = 6). It gives the same partition as the full form on 144 g = 4 and 528 g = 6 nodes. `fd4.jsonl` uses the full form.
5. **Wall-skipping tables.** Shared lock-free "wall seen" / "node seen" tables skip repeated walls. 2% are re-processed as a consistency check, with 0 mismatches.

## Checks against the papers

- Part II's count min(k₂−1, |A|−k₅)+1 cones per type at valency-4 non-trivalent walls: 0 mismatches in 516 (g = 6) + 270 (g = 8) walls.
- Signed Mult is equal across the cones of every non-trivalent wall checked: 658 (g = 4), 3,427 (g = 6).
- Valency-4 trivalent walls always have 3 candidates (T_{2,3}, T_{2,4}, T_{2,5}); 2 or 3 of them have det ≠ 0.
- The dot-product determinant (cofactor row times new column, Part I eq. ∗) was asserted equal to the direct determinant on every g = 4 candidate.

## Storage

- `fd_g6.sqlite`: 970 MB, about 1.5 KB per FD class including its walls and cones. Per row: fd ≈ 136 B, walls ≈ 70 B, cones ≈ 52 B.

## Files

- Library: `tmcore.py`, `blowup.py`, `deform.py`, `seeds.py`, `bfs.py`.
- Checks: `test_seeds.py`, `test_crosscheck.py`, `test_unpruned.py`, `check_paper_v4.py`, `fibre_check.py` (each says at its top how to call it). `old/deform_literal.py` is the literal regrowth of point 1, used by `test_crosscheck.py`.
- Output: `mult_db.py`, `make_jsonl.py`.
