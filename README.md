# Adding One to Mim-Width

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25136458.svg)](https://doi.org/10.5281/zenodo.25136458)

**Yuanhongde Wang** · December 2026 · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean statements](lean/Audit.lean) · [Exact tests](verification/)

For any nonempty finite simple graph $G$, replace each vertex by seven independent copies, preserving all joins between adjacent clouds. Give each copy its own private neighbor and make all private neighbors into a clique. The resulting graph has **mim-width exactly one more than $G$**. A different transform using three disjoint copies in place of the seven-vertex clouds does the same for **linear** mim-width. Both maps take the null graph to $K_2$.

This answers the additive-one question of [Dupré la Tour, Lafond and Ndiaye, ICALP 2026, article 83, §5, p. 83:17](https://doi.org/10.4230/LIPIcs.ICALP.2026.83) and settles the associated fixed-threshold recognition problem.

| Result | Construction or input |
| --- | --- |
| Ordinary mim-width increases by exactly 1 | $14n$ vertices for $n>0$, using seven twins and private shadows |
| Linear mim-width increases by exactly 1 | $6n$ vertices for $n>0$, using three disjoint copies and private shadows |
| Both recognition problems are NP-complete for every fixed integer $c\ge2$ and have no $2^{o(n)}$ algorithm under ETH | Iterate the appropriate operator $c-2$ times, starting with the published threshold-two theorem |
| NP-hard to distinguish linear mim-width at most $c$ from sim-width at least $2c$ for every fixed $c\ge2$ | Separate quartet construction with $4c-3$ terminal copies per point |

These are **two different** operators. There is no claim about width-one recognition, exact multiplication, a simultaneous increment by the same map or an arbitrarily large approximation gap at a fixed baseline.

## The projection step

For mim-width, induced matchings ignore edges on either individual shore; for sim-width they must be induced in the original graph. Across a cut separating no private pair, the shadows can add at most one matching edge. Conversely, if a matching among originals leaves a spare original on each shore, the shadows force an extra edge in the mim-value regardless of the placement of the shadows.

Project a clade onto points where at least four of the seven originals occur. A parent majority can be absent from both projected children. Assign that point to a child containing two or three of its copies. Graft assigned points onto the child tree one at a time. Every intermediate cut then has a lift with spare originals. For a new singleton, two copies exist **on each shore**, so use the orientation opposite the neighbor's majority. This handles the extra cuts introduced by the projection, not just the original majority cuts.

The linear variant selects a copy containing neither the globally first nor the globally last original vertex. The gap argument instead uses the fact that two demanded pairs of a quartet have a common rich arm at an unsatisfied three-way split; its private paths supply a matching induced even within each shore.

## Reproduce

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. The first build can require network access for the dependency sources and cache. No compiled project artifacts are included.

```sh
sha256sum -c SHA256SUMS
(cd lean && lake exe cache get && lake build MimThreshold)
bash verification/lean.sh
bash verification/python.sh
```

- [Compiler replay](verification/lean-output.txt): 17 proof modules plus an audit module. The strict verifier checks all 142 theorem probes and rejects any dependency outside `propext`, `Classical.choice`, `Quot.sound`.
- [Width tests](verification/operators.py), [results](verification/operators.json): exact subset DP on all 1,100 labelled inputs through five vertices. Both output witnesses are evaluated directly. A ten-vertex tree has widths 1 and 2. Additional full decisions include 28-vertex ordinary outputs by orbit DP and a 30-vertex linear output by reachable prefixes.
- [Quartet tests](verification/quartets.py), [results](verification/quartets.json): count-vector projection versus direct tree and order enumeration on every four-point system at $c=2,3$, all 32,768 five-point systems at $c=2$, and 4,877 six-point tests at $c=2$. The script also checks local induced paths and cuts through individual terminal blocks. These test the projection and local graph arguments; they are not a full width search of the complete quartet graph.

## Formal scope

| Paper component | Lean entry point |
| --- | --- |
| Cut matching, rooted clades, linear prefixes, least feasible widths | [Frame](lean/Frame.lean) |
| Private clique upper bound and spare-original lower bound | [GuardCut](lean/GuardCut.lean), [Spare](lean/Spare.lean) |
| Twin expansion, lifts and grafting | [OrdinaryUp](lean/OrdinaryUp.lean), [Seven](lean/Seven.lean), [Graft](lean/Graft.lean) |
| Three-copy linear layouts | [LinearUp](lean/LinearUp.lean), [LinearDown](lean/LinearDown.lean) |
| Both universal identities, output sizes and iteration | [Identities](lean/Identities.lean): `Guard.ordinary_identity`, `Guard.linear_identity`, `Guard.sizes`, `Guard.increase` |
| Exact quartet graph, gap, numerical bounds | [Construction](lean/Construction.lean), [Gap](lean/Gap.lean), [Threshold](lean/Threshold.lean): `Amplify.Instance.yes_bound`, `Amplify.Instance.no_bound` |

The graph identities and numerical promises are checked in the stated binary-clade and prefix conventions. Their equivalence with the usual unrooted ternary-tree and caterpillar definitions is explained in the paper. Lean does not certify Python execution, reductions from satisfiability, or machine running times. Complexity consequences use [ICALP 2026, Theorems 2 and 4](https://doi.org/10.4230/LIPIcs.ICALP.2026.83) externally. The latter recalls [Steel's reduction](https://doi.org/10.1007/BF02618470), with the caterpillar promise on YES instances.

## Context

The quartet paths and cross-gadget joins follow §3 of the source paper. For comparison see [Bergougnoux, Bonnet and Duron](https://doi.org/10.4230/LIPIcs.ICALP.2025.25) for the earlier fixed gap, [Bonnet](https://arxiv.org/abs/2612.04558) for arbitrary constant-factor hardness at variable baseline, and [Bonomo-Braberman, Brandwein and Sau, Theorem 22](https://arxiv.org/abs/2512.22975) for a related three-copy argument on a recursive graph family.

AI tools assisted substantially with mathematical exploration, drafting, formalization and checking. This preprint makes no claim of peer review or priority. Original material is [MIT licensed](LICENSE); cited works and dependencies retain their own licenses.
