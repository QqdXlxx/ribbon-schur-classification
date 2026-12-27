# Differences of ribbon Schur functions and the Durfee rank

[![Build Lean project](https://github.com/QqdXlxx/ribbon-schur-classification/actions/workflows/push.yml/badge.svg)](https://github.com/QqdXlxx/ribbon-schur-classification/actions/workflows/push.yml)

[Paper](paper/paper.pdf) · [Interactive blueprint](https://qqdxlxx.github.io/ribbon-schur-classification/blueprint/) · [Dependency graph](https://qqdxlxx.github.io/ribbon-schur-classification/blueprint/dep_graph_document.html) · [Lean proof](Tom41/Main.lean#L40) · [Paper to Lean](#paper-to-lean)

**Research draft** · [Review copy 1.0.0-rc.1](CHANGELOG.md) · [Citation](#citation) · [Rights and licensing](LICENSING.md)

When is the difference of two ribbon Schur functions a single Schur function?

$$r_\alpha-r_\beta=s_\nu$$

**Theorem A** gives $\nu_3\le 2$, so the Durfee rank of $\nu$ is at most two. **Theorem B** classifies all solutions with $\nu_3=2$ and $\nu_2\ge 3$. The six families in [Table 1](paper/paper.pdf#page=2), together with the two earlier lists of [Foster Tom](https://doi.org/10.1016/j.ejc.2020.103197), give the full classification in [Conjecture 4.1](https://arxiv.org/pdf/1810.00533v2#page=22).

## Read the proof

- **Interactive blueprint.** Read the [eight chapters](https://qqdxlxx.github.io/ribbon-schur-classification/blueprint/) or download the [PDF](https://qqdxlxx.github.io/ribbon-schur-classification/blueprint.pdf). In the [dependency graph](https://qqdxlxx.github.io/ribbon-schur-classification/blueprint/dep_graph_document.html), select node **41** and hover over **Lean** to open the [formal statement of Conjecture 4.1](https://qqdxlxx.github.io/ribbon-schur-classification/docs/Tom41/Main.html#Tom41.conjecture41).
- **Project files.** Browse the [manuscript source](paper/paper.tex), [blueprint source](blueprint/src/chapter/main.tex) and [statement checks](Check.lean).
- **Source on GitHub.** Start with [the definitions](blueprint/src/chapter/problem.tex) or [the final argument](blueprint/src/chapter/classification.tex). The chapter numbers belong to the blueprint. Numbered results in parentheses refer to the paper.
- **Formal statements.** [`TomNear`](Tom41/Tableaux.lean#L337) compares integer coefficients at every monomial, counting positive semistandard tableaux. [`Legal`](Tom41/Classification.lean#L22) requires two compositions of the same size and length $R$, a partition of that size, and $\alpha\ne(1^R)$. [`Matches`](Tom41/Classification.lean#L39) allows independent reversals and preserves the order of subtraction.

| Result | Lean declaration | Scope |
| --- | --- | --- |
| Theorem A | [`theoremA`](Tom41/Upper.lean#L9) | No length hypothesis. Missing parts are zero. |
| Theorem B | [`theoremB`](Tom41/Main.lean#L35) | [Six rows](Tom41/Classification.lean#L137) for $A>B\ge2$, $D>C\ge1$. [Parameter conversion](Tom41/Classification.lean#L169) gives $(a,b,c,d)=(A,B+1,C,D-C-1)$. |
| Tom, Theorem 3.1 | [`tom31`](Tom41/Progress.lean#L68) | $\nu_3\le1$ |
| Tom, Corollary 3.2 | [`tom32_extended`](Tom41/Progress.lean#L73) | $\nu_2\le2$, including the transpose boundary below |
| Tom, Conjecture 4.1 | [`conjecture41`](Tom41/Main.lean#L40) | Necessity under Tom’s hypotheses, stated in [`Target`](Tom41/Target.lean#L15) |
| Classification | [`classification`](Tom41/Main.lean#L42) | The signed identity holds exactly for the [union of the three lists](Tom41/Classification.lean#L127). |
| Entire columns | [`classification_all_columns`](Tom41/Main.lean#L49) | The same equivalence with every pair of entries in a column compared. |

**The boundary in Corollary 3.2.** In the [journal article](https://doi.org/10.1016/j.ejc.2020.103197), $c\ge1$ but (3.8)–(3.10) contain $1^{c-2}$ in the second ribbon. Restricting to nonnegative repetitions alone misses [the example](Tom41/TwoRowSchur.lean#L68) $r_{(2,2)}-r_{(1,3)}=s_{(2,2)}$ in that list. Lean handles $c=1$ by transposing the corresponding pairs separately. They [already occur in the first list](Tom41/Classification.lean#L94) up to reversal, so [the union is unchanged](Tom41/Transpose.lean#L416).

## Build the Lean files

Install [Lean via elan](https://leanprover-community.github.io/get_started.html). This repository pins Lean 4.36.0. The mathematical files use Lean and its standard library. The separate `checkdecls` tool verifies the names in the blueprint.

```sh
lake build
lake env lean -DwarningAsError=true Check.lean
```

The second command checks the types of the main results and inspects the transitive axiom dependencies of nine declarations. It fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. For a fresh kernel replay, run `LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v Tom41`.

## Build the blueprint

Use a Git clone with its GitHub origin, Python 3.12 or later, Graphviz with development headers, a C toolchain, curl and TeX Live including XeLaTeX, latexmk and scalable Computer Modern fonts (CM-Super). From the repository root, run

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r blueprint/requirements.txt
bash website/build.sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory site
```

The script builds the paper, runs `leanblueprint all`, generates the comparison graphs and builds the API documentation with doc-gen4. The first build downloads pinned tools and also generates the Lean standard library documentation. The assembled site uses local scripts and fonts. Graphviz lays out the diagram at build time. The browser provides zoom, pan and links to the corresponding Lean declarations. To rebuild just the manuscript, run `(cd paper && latexmk -pdf -halt-on-error paper.tex)`.

| View | How to interpret it |
| --- | --- |
| [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) | Authors supply the mathematical dependencies and completion marks. `checkdecls` checks that each cited Lean name exists. |
| [proofgraph](https://github.com/PierreSenellart/proofgraph) | Two scans of the manuscript separate references in proofs from all references. Four statements cite Theorem B only for its parameters. |
| [result-graph](https://github.com/PierreSenellart/result-graph) | The full JSON records statement and proof dependencies extracted from Lean. The SVG shows three levels of proof dependencies below `Tom41.conjecture41`. |

## Citation

[CITATION.bib](CITATION.bib) provides separate entries for the research draft and the software. Cite the manuscript by title. [CITATION.cff](CITATION.cff) identifies the software by its project name. Version 1.0.0-rc.1 is a review copy.

## Acknowledgements

The interactive guide uses Patrick Massot’s [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint). The blueprint templates and build workflow are adapted from the [PFR project](https://github.com/teorth/pfr/tree/79bcbdfb44809fefe22a9f9487793d5e588838ba). Pierre Senellart’s [proofgraph](https://github.com/PierreSenellart/proofgraph) and [result-graph](https://github.com/PierreSenellart/result-graph) provide the manuscript and Lean dependency graphs.

## Use of generative AI

OpenAI GPT-6.3 Astra

## Rights and distribution

The manuscript remains a research draft with all rights reserved. The proposed Apache 2.0 license for the original code and blueprint is pending approval. See [the proposed terms](LICENSING.md), [third-party notices](THIRD_PARTY.md) and [PFR license](blueprint/PFR-LICENSE).

## Website builds

Pushes to `main` produce a downloadable copy of the site in [GitHub Actions](https://github.com/QqdXlxx/ribbon-schur-classification/actions/workflows/push.yml). Pull requests run the build without uploading the site. The [Pages job](.github/workflows/push.yml) updates the [project website](https://qqdxlxx.github.io/ribbon-schur-classification/) only on a manual run from public `main` with `publish_pages` selected. It rechecks repository visibility, the Pages source and the current commit before deployment.

## Paper to Lean

<details>
<summary>Proofs by section, including alternative arguments and special cases</summary>

All numbers below refer to the manuscript. The links point to selected Lean declarations in the `Tom41` namespace. Where the proof takes a different route, the links lead to the argument used in Lean.

| Manuscript | Lean | What the proof uses |
| --- | --- | --- |
| [Theorems A and B](paper/paper.pdf#page=2) | [`theoremA`](Tom41/Upper.lean#L9), [`theoremB`](Tom41/Main.lean#L35) | The third part of ν is at most two. For the shapes in Theorem B, the six families give all solutions up to independent reversal. |
| [§2](paper/paper.pdf#page=3) | [`Tableaux.tom_ribbon_product`](Tom41/Reversal.lean#L476), [`Tableaux.tomCoeff_coarsening`](Tom41/Coarsening.lean#L278) | Ribbon multiplication and the signed expansion over coarsenings. |
| [§3 and Lemma 3.1](paper/paper.pdf#page=4) | [`Jacobi.represents`](Tom41/JacobiProof.lean#L266), [`Cut.RankThree.exclude`](Tom41/Cubic.lean#L526) | The lowest-degree terms give a determinant. Counting three labelled parts rules out order three. |
| [Lemmas 3.2–3.3](paper/paper.pdf#page=6) | [`Sumset.Mixed.split`](Tom41/Sumset.lean#L300), [`Sumset.period_structure`](Tom41/Sumset.lean#L804) | The signed sumset argument gives the periodicity needed for the cut words. |
| [Lemmas 4.1–4.3](paper/paper.pdf#page=7) | [`Paths.change_ordered`](Tom41/Paths.lean#L175), [`Paths.visibility`](Tom41/Paths.lean#L2394) | After a change of generators, shortest paths detect a nonconstant sequence of displacements. |
| [Proposition 4.4 and Lemma 4.5](paper/paper.pdf#page=9) | [`Paths.off_grid_classification`](Tom41/Paths.lean#L2413), [`Paths.small_off_grid_index`](Tom41/Residues.lean#L237) | Each monomial has at most three off-grid factors. If all triples have the same residues, each contains an index below d. |
| [Lemma 5.1](paper/paper.pdf#page=10) | [`Degree.degree_step`](Tom41/Degree.lean#L83) | **Special case.** Weighted matchings and a determinant expansion give the degree bounds needed in Proposition 5.2. Lean omits the general rank formula. |
| [Propositions 5.2–5.3](paper/paper.pdf#page=11) | [`exclude_triple`](Tom41/Progress.lean#L146), [`Descent.Candidate.smaller`](Tom41/Descent.lean#L460) | A common residue forces divisibility of every index, allowing strict descent in weight. |
| [§6](paper/paper.pdf#page=13) | [`Duality.transpose_diff_iff`](Tom41/Duality.lean#L186), [`Giambelli.six_families`](Tom41/Giambelli.lean#L706) | A two-hook determinant proves the six identities. Lean uses transposition for equalities of ribbon differences, which suffices here. |
| [Lemma 7.1](paper/paper.pdf#page=14) | [`Tableaux.rank_two_row_count`](Tom41/Compare.lean#L162), [`Prefix.interval_test`](Tom41/PrefixCharacter.lean#L62) | **Alternative proof.** Direct coefficient identities replace the general matrix evaluation. |
| [Lemmas 7.2–7.3](paper/paper.pdf#page=14) | [`Lengths.both`](Tom41/Lengths.lean#L421), [`Tableaux.TomNear.end_pairs`](Tom41/DifferentEnds.lean#L518) | The two ribbons agree in their multisets of row and column lengths and in both unordered pairs of end lengths. |
| [§§7.2–7.3](paper/paper.pdf#page=14) | [`Prefix.prefix_identity`](Tom41/PrefixIdentity.lean#L171), [`Align.occ_count`](Tom41/AlignMark.lean#L46) | **Special cases.** Lean counts one nonempty interval and groups marked parts by the weight to their left. It omits the full subset polynomial and the formal derivative identity. |
| [Lemma 8.1 and §8.2](paper/paper.pdf#page=20) | [`Mixed.first_prefixes`](Tom41/First.lean#L168), [`Prefix.jet_x`](Tom41/PrefixAxes.lean#L105), [`Prefix.jet_y`](Tom41/PrefixAxes.lean#L91) | The lemma locates the first difference and determines the common prefixes. The subsequent path comparison uses only the axes and first-order terms. |
| [Proposition 9.1](paper/paper.pdf#page=21) | [`distinct_ends_table`](Tom41/DistinctEndsTable.lean#L56) | The classification covers all pairs in which the first and last letters of each cut word differ. |
| [Proposition 10.1](paper/paper.pdf#page=27) | [`Align.Scene.simultaneous`](Tom41/AlignLeading.lean#L381), [`Align.triple_difference`](Tom41/Align.lean#L66) | Independent reversals align the central runs. The three-part count uses only the required local bit patterns, bypassing the general sign and displacement rules. |
| [Lemma 11.1](paper/paper.pdf#page=33) | [`Align.Common.positions`](Tom41/AlignExterior.lean#L407), [`Align.Common.rows`](Tom41/AlignRows.lean#L89) | The proof determines the possible positions of the cuts when the exterior words agree. |
| [Lemmas 11.2–11.3](paper/paper.pdf#page=33) | [`Outer.exterior_equal`](Tom41/Outer.lean#L226) | **Alternative proof.** Quadratic and cubic coefficients force the exteriors to agree. Lean bypasses the bounds on zero runs and the adjacent-row argument. |
| [Proposition 11.4 and §11.2](paper/paper.pdf#page=35) | [`Outer.bound`](Tom41/Outer.lean#L233), [`Align.zero_rows`](Tom41/AlignRows.lean#L133) | Each word has at most one exterior cut. This settles the case in which both words begin and end in 0. Transposition handles words beginning and ending in 1. |

</details>
