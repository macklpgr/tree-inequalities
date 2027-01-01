# Linear inequalities in tree densities

Mack Grenfell · 31 December 2026 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Version 1.0.0](https://github.com/macklpgr/tree-inequalities/releases/tag/v1.0.0)

Which weighted sums of tree densities are nonnegative on every finite graph? For trees with the same number of edges and diameter at most three, a polynomial in one variable decides the question. At diameter four the question becomes undecidable even for a fixed list of trees. In each dimension one list can express every system of rational homogeneous linear inequalities that a program can enumerate. The construction reads integers from ratios of neighbouring degrees. Bipartite test graphs suffice.

## Scope and verification

The result concerns linear combinations of equal-size trees. The general cone construction takes the dimension of the target cone as input. For comparisons on nonnegative weights the enumerator alone suffices. Run `python3 -B check/check.py` and compare with [the recorded output](check/output.txt). Exact checks cover 12,089 moment identities on 1,099 labelled hosts, 340 decoder examples, a weighted graph with 257 vertices and 874 tree encodings on a bipartite graph. These checks do not establish the general proof.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Provenance

OpenAI Codex developed the arguments and wrote the paper under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/tree-inequalities/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
