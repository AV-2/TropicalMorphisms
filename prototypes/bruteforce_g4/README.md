# Exhaustive search in genus 4

This search does not cross walls and shares no code with the other programs. It lists all gluing data of degree 3 on the trees with 10 vertices that can be full-dimensional, and keeps those whose edge-length matrix has a determinant different from 0.

- A full-dimensional morphism of genus 4 has a target tree with 10 vertices. By the dimension formula it is *change-minimal* (its change at a vertex of valency v is 3 - v), so that no vertex of the tree has valency above 3. There are 37 such trees, with 289,472
  change-minimal gluing data on numbered sheets. `lemma_check.py` tests this step on small cases, among all gluing data (`python lemma_check.py 2 4 5 6`).
- `enumerate_cm.py` lists them and applies the filters; `fd4.py` sorts the survivors into isomorphism classes and writes `fd4.jsonl`. 4,533 data on numbered sheets are full-dimensional. **Result: 144 classes over all 17 trivalent graphs, 140 with multiplicity 1 and 4 with multiplicity 2.** These are the same
  144 as those found by crossing walls.
- `validate.py` takes random points over each trivalent graph and counts the morphisms in the fibre with their multiplicities. With 300,000 points for each of the 17 graphs the count was always 2.
- `three_loops.py` looks at the loop of three loops, an example of Part I.

To repeat it (a few minutes; the first program uses 16 processes):

    python enumerate_cm.py
    python fd4.py
    python validate.py 20000
    python -m unittest test_core

| graph | edges | \|Aut H\| on the edges | classes | multiplicity 1 | multiplicity 2 |
|---|---|---|---|---|---|
| 1 | 03 04 05 12 14 15 23 25 34 | 12 | 6 | 6 | 0 |
| 2 | 03 04 05 13 14 15 23 24 25 | 72 | 3 | 3 | 0 |
| 3 | 03 04 05 12 12 15 24 34 35 | 8 | 15 | 15 | 0 |
| 4 | 03 04 05 14 15 15 23 23 24 | 16 | 19 | 19 | 0 |
| 5 | 03 04 05 12 12 15 25 34 34 | 32 | 7 | 7 | 0 |
| 6 | 04 05 05 13 13 15 23 24 24 | 48 | 5 | 4 | 1 |
| 7 | 00 01 14 15 23 24 25 34 35 | 4 | 12 | 12 | 0 |
| 8 | 00 01 14 15 23 23 25 34 45 | 4 | 23 | 23 | 0 |
| 9 | 00 01 14 15 23 24 24 35 35 | 8 | 10 | 9 | 1 |
| 10 | 00 01 15 15 23 24 25 34 34 | 8 | 7 | 7 | 0 |
| 11 | 02 03 05 12 13 14 23 44 55 | 4 | 12 | 12 | 0 |
| 12 | 01 03 05 12 14 23 23 44 55 | 4 | 9 | 8 | 1 |
| 13 | 01 04 05 12 13 23 23 44 55 | 8 | 4 | 4 | 0 |
| 14 | 02 02 05 13 13 14 23 44 55 | 8 | 4 | 4 | 0 |
| 15 | 01 02 03 12 15 24 33 44 55 | 6 | 3 | 2 | 1 |
| 16 | 02 04 05 12 12 13 33 44 55 | 4 | 3 | 3 | 0 |
| 17 | 01 02 03 14 15 22 33 44 55 | 8 | 2 | 2 | 0 |

Edges are pairs of the vertices 0 to 5. `fd4.jsonl` has one line per class: the tree, the partitions at its vertices and edges, the graph, the edge-length matrix (rows: edges of the graph, columns: edges of the tree), its determinant and the multiplicity.
The tests of the Julia package read it.
