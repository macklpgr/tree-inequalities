# Lean proofs for *Linear inequalities in tree densities*

These files verify the mathematical reduction in Section 2 and the path estimates in Sections 5–6. The two developments are independent.

## Diameter at most three

[`Small.small_diameter`](Trees.lean) treats any finite family of trees with the same positive edge count and any real coefficients. It proves the equivalence of three conditions.

1. The weighted sum of homomorphism densities is nonnegative on every nonempty finite simple graph.
2. It is nonnegative on every complete bipartite graph with two nonempty parts.
3. For every real $z>0$ the following expression is nonnegative.

$$
\sum_l c_l (z^{i_l}+z^{j_l})
$$

Here $i_l,j_l$ count leaves on the two ends of a central edge. The expression is twice the paper’s $f(z,1)$. The zero-edge case is covered by `singleton_density`.

The graph model uses symmetric, irreflexive adjacency. [Centres.lean](Centres.lean) defines a short tree by paths of at most three steps between all pairs and a separating cut for every edge. It finds a central edge. [Size.lean](Size.lean) counts both orientations of every edge. [Trees.lean](Trees.lean) transports edge-preserving maps through a vertex bijection. [DoubleStars.lean](DoubleStars.lean) counts those maps by independent choices at leaves. [Criterion.lean](Criterion.lean) proves homogeneity and obtains a rational witness to strict negativity by continuity.

For rational coefficients, deciding the resulting polynomial sign condition by real root isolation remains external. The proof uses classical choices and supplies no executable decision procedure.

## Paths in the diameter-four construction

[Hosts.lean](Hosts.lean) constructs degrees, transition probabilities and the measure $\nu$ from a finite symmetric matrix with entries in $[0,1]$ and strictly positive vertex probabilities. It proves edge reversal, $U\ge 1/16$ on the incoming interval at positive degree, and allowed probability at least $1/8$ at good states. Sums over neighbours include repeated ratios.

[Propagation.lean](Propagation.lean) defines $B$ as the states with incoming ratio in $[1/6,1/3]$ from which no finite allowed path reaches a terminal. For $E=e+1$, $3^e\ge16$ and $0<\eta\le1/100$, `Host.propagation` proves

$$
c\eta^4\,\omega(B)\le 3200\,\mathcal E.
$$

The explicit input `Separation D c` requires $c>0$, $D(x,a)\ge0$ everywhere and $D(x,a)\ge c$ for $a\in[1/6,1/3]$. Applying it to the paper’s $D_*$ uses part 1 of the decoder stability lemma. At isolated vertices one can set $D=c$ since their weight is zero. The error $\mathcal E$ sums $D S T U$ against the incoming ratio law and $\nu$.

[Paths.lean](Paths.lean) and `Host.read_edge` prove a sharper integer estimate. Suppose $0<\delta\le1/2$, $\delta/2\le u\le1/20$ and $0\le\eta\le\delta^2/1000$. If an initial ratio is within $\eta$ of $4+u$ and a path of $k$ further steps reaches a terminal, then

$$
\left|u-\frac1{k+1}\right|\le 25\eta/\delta.
$$

The proof works backwards. For successive offsets $v,w$ from four, the local test gives $|w-(1+w)v|\le6\eta$. The lower bound $w\ge\delta/4$ makes $24\eta/\delta$ an invariant error bound. This avoids summing errors over the length of the path.

[Reading.lean](Reading.lean) combines the estimates. For positive $\eta$ in the same range, let $M$ be the set of vertices where some eligible $u$ has neighbour probability at least $\rho$ in $[4+u-\eta,4+u+\eta]$ yet no positive integer $n$ satisfies $|u-1/n|\le25\eta/\delta$. Then `Host.missed_mass` gives

$$
c\eta^4 3^e\rho\,\nu(M)\le 3200\,\mathcal E.
$$

Take $\rho=1/(2N)$ in the paper. Outside $M$, `Host.simultaneous` supplies reciprocals for all such slots at once. The intervals may overlap.

The decoder stability proof, the construction of the moment polynomials and hosts, and the cone and undecidability theorems are outside this verification.

## Offline replay

Use Lean **4.37.1** and an already compiled mathlib checkout at **`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`**, including its built dependencies. Set `PACKAGES` to the absolute path of the existing `.lake/packages` directory.

```sh
./replay.sh "$PACKAGES"
```

The script looks for Lean in the standard elan toolchain directory. Set `LEAN_BIN` to override the executable. It checks the Lean version and relies on the supplied mathlib build for the revision. It uses a fresh temporary directory here, runs the files sequentially with `nice -n 10`, `-j1` and `-DwarningAsError=true`, and removes the build files on exit. It makes no downloads.

All declarations are under `TreeInequalities`. The main results include `#print axioms` checks. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
