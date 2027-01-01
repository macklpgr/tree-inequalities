# Radius-two trees and the upper cone bound

All names below are under `TreeInequalities`. The strongest result is
[`Site.Decoder.upper_construction`](Calibration.lean), a **conditional proof of the upper inclusion** in Section 7. For a closed convex cone containing the nonnegative orthant it gives a single rational matrix on a finite tree list fixed by the edge count. On every nonempty finite simple graph its image equals the Section 7 statistic. On every finite weighted host the statistic belongs to the cone, and every nonzero value belongs to its interior.

## Inputs to the theorem

* The parameter type has finite positive size $s$. The output type is finite. `ArithmeticMargin` requires the Section 3 lower bound $(\prod u_i)^b$ at every tuple of positive integer reciprocals, against every nonnegative dual vector with sum one.
* The [decoder](Statistic.lean) supplies $\Delta,P_z,z_s,h(z)$. Its `Weights` certificates are rational moment expansions with weights at most $16N,4N,Z,B$ respectively, giving each free ratio weight one and $m_j$ weight $j+1$.
* [`RealApprox`](Calibration.lean) requires $N\ge2$, $c>0$, $L\ge0$, nonnegative defect, a bound $M$ on $g$ on the data box and a coordinatewise Lipschitz bound $L$ from that box to the unit cube. At every rooted weighted host, $0<\tau\le1$ and $\Delta\le c\tau^a$ must supply a [`Model`](Model.lean). It consists of $u_i\in[0,1/20]$ and $N$ real slots in $[0,1/20]\cup[4,5]$ including every $4+u_i$. The errors in $z_s$ versus $\prod u_i$, $P_z$ versus the slot product on $[1/6,1/3]$, and $N m_j$ versus the slot power sums through order $2N$ must be at most $\tau$. Each score differs from $g(u)$ by at most $L\tau$. Order zero uses the actual row sum, so this hypothesis excludes small defect at isolated roots.
* Set $k=2Na$. Require $A\ge sb+2$, even $\ell\ge\max(4A,kA)$, $E=e+1\ge\max(16N+22,16N+18+2(Z\ell+B))$ and $3^e\ge16$. [`Budget.calibrate`](Calibration.lean) chooses integer penalties. The result proves existence without providing an executable algorithm.

## What is proved

* **Section 4.** [`Crown.diameter`, `bridges`, `darts`, `density`](Crown.lean) verify explicit trees and count graph homomorphisms. [`Crown.monomial`](Moments.lean) clears the degree denominators, including at isolated roots. [`Site.Form.compile`](Expansion.lean) works for any rational sum of moment monomials within the weight budget.
* **Section 5.** [`Host.slot_mass`](SlotMass.lean) derives mass $1/(2N)$ within $\varepsilon$ of every real model slot from moment errors at most `Host.threshold N ε`, an explicit constant times $\varepsilon^{2N}$. The proof uses a [polynomial test](Isolation.lean) and [moment estimates](Discrepancy.lean). Slots may coincide. [`Host.residual_mass`](Defect.lean) applies this to the sum-of-squares defect at positive degree given nearby model power sums. The same file proves `Site.residual_form`, `Site.Decoder.weights_of_residual` and the arithmetic of the paper's edge budget in `Site.Decoder.paper_size`. [`Approximation.separated` and `regular`](Assembly.lean) derive separation, bounds and the heavy intervals.
* **Sections 6–7.** [`Host.variable_mass`](Canopy.lean) propagates the maximum blocked charge over vertex-dependent tolerances. This avoids summing dyadic bands. [`transfer`](Margin.lean), [`paid`](Payment.lean) and [`strict_dual`](Interior.lean) prove strictness. [`Site.charge_form`](Tests.lean) checks the integrated path cost. [`Site.Decoder.matrix`](Statistic.lean) assembles the statistic. [`cone_upper`](Duality.lean) uses separation and compactness for interior membership.

## Open steps

The real-slot approximation from small defect, the Newton decoder and its individual weight certificates, and the Diophantine margin construction remain open here. The development does not construct witness hosts, prove the bipartite lift or the reverse inclusion, realize rational rays, or establish undecidability.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
