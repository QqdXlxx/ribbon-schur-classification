# Third-party notices

The [copyright notices](third-party/NOTICE.txt) and license texts below accompany the source and built website. They cover their respective components. The project’s own terms apply separately to the paper, formalization and blueprint. Please keep the applicable notices and licenses with any redistributed copies.

## Blueprint and documentation

The blueprint reuses templates and workflow conventions from *Formalization of the Polynomial Freiman-Ruzsa Conjecture of Marton* by the [PFR contributors](https://github.com/teorth/pfr/blob/79bcbdfb44809fefe22a9f9487793d5e588838ba/CITATION.cff), [revision 79bcbdf](https://github.com/teorth/pfr/tree/79bcbdfb44809fefe22a9f9487793d5e588838ba). The adaptations cover the chapter structure, TeX entry points, styles, site links and build workflow. The proof text concerns ribbon Schur functions.

The following components use the [Apache License 2.0](third-party/Apache-2.0.txt).

| Component | Use |
| --- | --- |
| [PFR](https://github.com/teorth/pfr) | Blueprint templates and workflow |
| [Lean Blueprint 0.0.20](https://pypi.org/project/leanblueprint/0.0.20/), [plastexdepgraph 0.0.5](https://pypi.org/project/plastexdepgraph/0.0.5/) and [plastexshowmore 0.0.2](https://pypi.org/project/plastexshowmore/0.0.2/) | Theorem pages, dependency diagram and collapsible proofs. The site renders the graph layout at build time and keeps pan, zoom and theorem links in the browser. |
| [Lean 4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0) and [doc-gen4 4.36.0](https://github.com/leanprover/doc-gen4/tree/v4.36.0) | API pages, including documentation for Init, Lean, Std and Lake. The site uses local assets in the generated pages. |
| [MathJax 3.2.2](https://github.com/mathjax/MathJax/tree/3.2.2) | TeX and SVG rendering, including the mhchem extension in the full bundle |

For the three Python plugins, the license texts and notices come from the pinned distributions. The [notices](third-party/NOTICE.txt) include the attribution supplied by Patrick Massot in the Lean Blueprint and plastexdepgraph distributions.

## Other website components

| Component | License |
| --- | --- |
| [plasTeX 3.1](https://pypi.org/project/plasTeX/3.1/) HTML theme and scripts | [MIT](third-party/plasTeX.txt) |
| [D3 5.15.0](https://github.com/d3/d3/tree/v5.15.0) | [BSD 3-Clause](third-party/d3.txt) |
| [jQuery 1.11.1](https://github.com/jquery/jquery/tree/1.11.1) | [MIT](third-party/jquery.txt) |
| [js-cookie 3.0.1](https://github.com/js-cookie/js-cookie/tree/v3.0.1) | [MIT](third-party/js-cookie.txt) |
| [svgxuse 1.1.20](https://github.com/Keyamoon/svgxuse/tree/v1.1.20) | [MIT](third-party/svgxuse.txt) |
| [IcoMoon Free](https://github.com/Keyamoon/IcoMoon-Free) icons by IcoMoon, scaled and collected in the plasTeX theme’s SVG sprite | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |

## Tools used during the build

[checkdecls](https://github.com/PatrickMassot/checkdecls/tree/3d425859e73fcfbef85b9638c2a91708ef4a22d4) checks the Lean names in the blueprint. [proofgraph](https://github.com/PierreSenellart/proofgraph/tree/e76af3abd54c0ace534d05ef399feb54e03b225b) extracts manuscript references. [result-graph](https://github.com/PierreSenellart/result-graph/tree/2ee55ff6e521eabe71ecddac797e12f64448a5b6) extracts declaration dependencies. The two Lean tools use Apache 2.0. The LaTeX package uses the [LaTeX Project Public License 1.3c](https://www.latex-project.org/lppl/lppl-1-3c/) or later.

[PyGraphviz](https://pygraphviz.github.io/) and [Graphviz](https://graphviz.org/) lay out the diagrams. The published site includes rendered SVGs and graph data. The graph layout executables and WebAssembly binaries stay out of the distribution.
