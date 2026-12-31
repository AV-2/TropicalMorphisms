# TropicalMorphisms

Programs used for the computations in Section 6 of

> Alejandro Vargas, *Catalan-many tropical morphisms to trees; Part II: A space and a count*, [arXiv:2609.09109](https://arxiv.org/abs/2609.09109).

**The code will be added here.** At the moment this repository holds only this description and the licence.

## What the programs compute

For even genus *g*, the paper studies tropical morphisms of degree *g*/2 + 1 from metric graphs of genus *g* to metric trees. The programs list the
*full-dimensional* ones up to isomorphism: the combinatorial types whose cone of edge lengths has the largest possible dimension, 3*g* − 3, in the
moduli space of metric graphs. They also compute the edge-length matrix and the multiplicity of each one.

| genus | degree | trivalent graphs | full-dimensional morphisms |
|---|---|---|---|
| 4 | 3 | 17 | 144 |
| 6 | 4 | 388 | 651,495 |
| 8 | 5 | 21,096 | 24,252,959,821 |

The search starts from known morphisms, contracts an edge of the target tree, and finds all full-dimensional morphisms that have the result as a limit. It
repeats this with every new one. For each trivalent graph, a volume computed from the list must equal a Catalan number (2, 5 and 14 for genus 4, 6 and 8);
Section 6 proves that this happens only if the list is complete. All graphs of genus 6 and genus 8 pass this test.

## How the programs were written, and how far to trust them

- They were written by AI agents (Claude, by Anthropic), directed by the author, from the definitions in Part I
  ([arXiv:1909.12924](https://arxiv.org/abs/1909.12924)) and Part II: first in Python, then in Julia and, for most of the computation in genus 8, in Rust.
  See the AI Declaration in the paper.
- An earlier prototype by the author, in Perl, is at [AV-2/Tropical](https://github.com/AV-2/Tropical) (`GlueingDatum.pm`).
- **The programs have not been formally verified.** The numbers above are exact provided that the programs are correct.
- Edge-length matrices and multiplicities are computed in exact arithmetic. In our tests the Julia and Rust versions gave identical results, and for genus 4 a
  separate exhaustive search gave the same 144 morphisms.

## Data

The lists for genus 8 take 293 GB, too much for this repository. The lists for genus 4, 6 and 8 will be published on Zenodo and linked from here.

## Licence

GNU General Public License, version 3; see `LICENSE`.
