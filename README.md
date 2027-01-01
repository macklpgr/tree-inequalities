# Linear inequalities in tree densities

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/tree-inequalities/releases/tag/v1.0.1)

Which rational linear combinations of tree densities are nonnegative on every finite graph? For trees with the same number of edges and diameter at most three, a polynomial in one variable decides the question. At diameter four the question becomes undecidable even for a fixed list of equal-size trees. In each output dimension one list can express every computably enumerable system of rational homogeneous linear inequalities by a rational substitution in the coefficients. The construction reads integers from ratios of neighbouring degrees. Bipartite test graphs suffice.

## Changes since [v1.0.0](https://github.com/macklpgr/tree-inequalities/releases/tag/v1.0.0)

Corrected the witness quantifiers in the arithmetic encoding and made the edge bound explicit. A backwards estimate improves the integer-reading error from 5000η/δ³ to 25η/δ.

## Scope and verification

The tree list depends only on the ambient dimension. Computing the substitution in general also requires the dimension of the span of the enumerated constraint vectors. For nonnegative weights, adding the coordinate vectors gives full span, so the enumerator alone suffices.

Run `python3 -B check/check.py` and compare with [the recorded output](check/output.txt). Exact checks cover 12,089 moment identities on 1,099 labelled hosts, 340 decoder examples, a weighted graph with 257 vertices and 874 tree encodings on a bipartite graph. These checks do not establish the stability or error estimates for unbounded path lengths.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean proves the small-diameter classification, the polynomial criterion and the path estimates including the improved error bound. The later proof below covers isolation and stability estimates and one direction of the cone construction. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Given the arithmetic margin, real-slot approximation and polynomial weight bounds, Lean constructs a rational matrix on trees of diameter at most four and proves the upper cone inclusion, with interior membership for nonzero outputs. The assumptions alone give no concrete decoder or nonzero witness. Reverse inclusion and undecidability remain outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/tree-inequalities/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
