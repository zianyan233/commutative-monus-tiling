# Wang Tiles and Monus Extensions of Finite Commutative Semirings

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25133654.svg)](https://doi.org/10.5281/zenodo.25133654)

For the earlier finite-table undecidability result allowing noncommutative inputs, see the [companion preprint](https://github.com/zianyan233/monus-embedding-undecidability). This work handles commutative inputs via an independent tiling construction.

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Preprint · 13 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Oracle reduction](lean/Survey.lean) · [Results](RESULT.json)

**Commutative multiplication does not make monus embeddability decidable.** Even on finite commutative input tables with `3x = 2x`, no total computable test can answer:

- **yes** on every input embedding in some **finite commutative** semiring with monus, and
- **no** on every input embedding in **no** semiring with monus, even allowing infinite and noncommutative targets.

The test must halt on all valid inputs. On intermediate cases it may answer either way. Thus each of the four decision problems, obtained by independently requiring a finite target or a commutative target, is undecidable.

There is also a finite commutative input of size at most `3^99` that embeds in a commutative target but in no finite target. This is an existence bound, not an explicit enumeration of its operation tables.

## Which problem?

[Aglianò's question at Dagstuhl 25081, §4.3](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue02/25081/DagRep.15.2.89/DagRep.15.2.89.pdf#page=17) asks for a structural characterization. An earlier [finite-obstruction criterion](https://github.com/zianyan233/monus-semiring-embedding) gives one, without a stopping bound. A [subsequent undecidability argument](https://github.com/zianyan233/monus-embedding-undecidability) uses noncommuting products and does not settle commutative inputs. This preprint gives a different reduction, from tilings.

- The input specifies both operations and the constants of a finite commutative unital semiring. The additive relation `x ≤ y` iff `y = x + t` for some `t` is antisymmetric.
- The target has the same natural-order convention and a subtraction satisfying `x ∸ y ≤ t` iff `x ≤ y + t`. No multiplicative law for subtraction is required.
- An embedding preserves 0, 1, + and multiplication, and is injective. It need not reflect the order. This is not the test for a subtraction on the original finite carrier.
- The word **total** matters. Parallel searches for a finite commutative target and for a first-order contradiction with arbitrary targets can distinguish the two extremes if divergence on other inputs is allowed.

## Why tilings?

A system of *n* tile types determines a finite list of source tables, each of size at most `3^(7n+22)`. The list uses only the two local adjacency relations, not a known tiling. Finite tests select tables that carry suitable labels. Each oracle query is on the **unlabelled table**.

1. A plane or torus tiling gives a commutative convolution algebra with coefficients capped at two. Two sets of tags modulo 13 hide the grid shifts. Products within each of two families of generators collapse to the same constant function. Only `7n+22` words are needed before taking additive sums.
2. In any target, subtraction recovers two hidden shifts. One acts on the left, the other on the right, so the two actions commute even if the target does not. A maximal additive lower ideal selects one tile in every translated decomposition. This forces a tiling of the quadrant, and hence of the plane. In a finite target the actions are eventually periodic, yielding a torus tiling.
3. A total test as above, disjoined over this list, would separate torus-tileable systems from those that cannot tile the plane. This contradicts [Gurevich and Koryakov, Theorem 1 and Lemmas 1–2](https://web.eecs.umich.edu/~gurevich/Opera/16en.pdf). [Jeandel and Rao's 11 aperiodic tiles](https://doi.org/10.19086/aic.18614) give the size bound in the example.

## Proof map

| Argument | Files and selected declarations |
| --- | --- |
| Plane, quadrant and torus conventions | [Grid](lean/Grid.lean), [Bridge](lean/Bridge.lean): `Rules.from_quadrant`, `Rules.from_periods` |
| A common selector and compatible neighbours | [Selector](lean/Selector.lean), [Stencil](lean/Stencil.lean), [Walk](lean/Walk.lean): `exclusive`, `hidden`, `choose_tile` |
| Capped convolution, tags and local rules | [Count](lean/Count.lean), [Convolution](lean/Convolution.lean), [Tags](lean/Tags.lean), [Tiles](lean/Tiles.lean): `Conv.assoc`, `Bands.full`, `Bands.stamps` |
| A bounded finite input independent of the tiling's period | [Palette](lean/Palette.lean), [Arena](lean/Arena.lean): `Palette.bound`, `Bands.size`, `Bands.label` |
| Both directions, with independent target flags | [Shuttle](lean/Shuttle.lean): `read_back`, `forward`, `reduction` |
| Numbered tables and finite Boolean search | [Tables](lean/Tables.lean), [Checks](lean/Checks.lean), [Survey](lean/Survey.lean): `survey`, `search_correct`, `any_target`, `finite_target`, `separation` |

The main namespace is `Domino`. The three supporting modules `Count`, `Tables` and `Checks` use `MonusDecision` from the earlier MIT-licensed finite-table project. Lean verifies the bounded reductions **relative to an oracle** and the conditional example from an aperiodic system. It does not implement an embedding oracle. The classical tiling theorems are cited, not re-proved. The computability inference, semidecision discussion and optional strengthening to inputs satisfying `x² = x³` are in the paper, not the formal claim.

## Reproduce

Use Bash, Git, Python 3.9+, elan and the pinned Lean 4.33.1 / Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root:

```sh
sha256sum -c SHA256SUMS
bash verification/python.sh
cd lean
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' *.lean | sort -u)
lake build
cd ..
bash verification/lean.sh
```

The [Lean replay](verification/lean.sh) uses a fresh directory for all 15 local modules and treats warnings as errors. The [54 axiom reports](verification/lean-output.txt) use only subsets of `propext`, `Classical.choice`, `Quot.sound`.

The [Python replay](verification/python.sh) checks literal finite arrays and tables, with no floating point or random sampling. The [torus check](verification/torus_exact.py) makes 39,424 comparisons: 154 binary labellings against 256 pairs of rules, including periods of length one. The independent [selector check](verification/selector_exact.py) covers 435 topologically labelled capped additive tables through six elements, with [negative controls](verification/selector_exact.json). See the [transcript](verification/python-output.txt). The tests are not the proof of undecidability.

**Disclosure.** The mathematics, formalization, code and manuscript were developed with substantial AI assistance. Kernel checks and independent replay do not establish priority or constitute peer review.
