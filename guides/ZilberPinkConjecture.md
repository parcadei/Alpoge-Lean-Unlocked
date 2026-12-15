# Zilber–Pink Conjecture

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-zilber-pink`

## 1. What the Theorem Asserts

Let $S$ be a special subvariety of a Shimura variety, let $V\subseteq S$ be an irreducible subvariety, and let $T\subseteq S$ be special.
The expected dimension of an intersection component $W$ of $V\cap T$ is $\dim V+\dim T-\dim S$.
The component is **atypical** precisely when it exceeds that expectation:

$$
\dim V+\dim T<\dim W+\dim S.
$$

Equivalently, intersecting with $T$ imposes fewer independent conditions on $V$ than its codimension in $S$ suggests.
For example, if $V$ is a curve in a threefold $S$, even a single isolated intersection point with a special curve $T$ is atypical: the expected dimension is $1+1-3=-1$.

Zilber–Pink asserts that **as $T$ ranges over all special subvarieties of $S$, finitely many maximal atypical pieces suffice**.
The effective theorem goes further: it bounds both the number and the defining complexity of a closely related family of subvarieties, called optimal subvarieties.

### Defect and optimality

The formalization starts with an ambient set $X$ and a family $\mathcal F$ of functions on it.
A closed set is the common zero locus in $X$ of some subfamily of $\mathcal F$.
A subvariety is a nonempty closed set $W$ such that $W\subseteq Y\cup Z$ for closed $Y,Z$ implies $W\subseteq Y$ or $W\subseteq Z$.
Its dimension counts strict inclusions, not members, in a chain:

$$
\dim W=\sup\{m\in\mathbb N:\exists\,W_0\subsetneq\cdots\subsetneq W_m\subseteq W
\text{ with every }W_i\text{ a subvariety}\}.
$$

Given a distinguished family of special sets, the **defect** of $W$ measures the gap between its dimension and the least dimension of a special set containing it:

$$
\delta(W)=\inf\{\dim S:S\text{ special},\ W\subseteq S\}-\dim W.
$$

The infimum is taken in $\mathbb N$ and the subtraction in $\mathbb Z$.
In particular, the definition needs only the dimension of a smallest-dimensional special enclosure, not a choice of enclosure.

A subvariety $W\subseteq V$ is **optimal in $V$** if every strictly larger subvariety $W'$ inside $V$ has strictly greater defect:

$$
\forall\,W',\qquad W\subsetneq W'\subseteq V
\quad\Longrightarrow\quad \delta(W)<\delta(W').
$$

Thus $V$ itself is always optimal in $V$.
For a proper subvariety to be optimal, its special enclosure must shrink enough to more than compensate for the loss of dimension.
For instance, if a curve has defect $2$, a point on it of defect $0$ or $1$ is optimal whenever the curve is its only strict enlargement inside the curve.

See the definitions of [dimension, defect and optimality](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean#L120-L133) and the corresponding [atypicality and finiteness predicates](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean#L135-L151).

### The pure and mixed settings

Both settings begin with an integral Lie lattice of rank $n\in\mathbb N$.
Writing $c_i$ for its adjoint matrices, put $A(x)=\sum_i x_i c_i$ and $K_{ij}=\operatorname{tr}(c_ic_j)$.

- **Pure case.** A period point $J\in\mathbb R^n$ satisfies $A(J)^3=-A(J)$ and $-K(I+2A(J)^2)$ is positive definite. The domain is the connected component of the period set containing $J_0$. Its frames are full-rank bases of the $i$-eigenspaces of $A(J)$, with $\operatorname{rank}A(J_0)/2$ columns. Special sets are defined using rational subspaces closed under the Lie bracket. [Pure definitions](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean#L15-L103)
- **Mixed case.** A datum $D$ supplies a Lie lattice and a grading defined by $A(w)$. Period points involve a pure part of grade $0$, a real vector of grade $1$ and a complex vector of grade $2$. At $\mu\in\mathbb C^n$, frames satisfy $A(\mu)^{\mathsf T}B=-B$. The orbit relation allows both $\gamma\in\Gamma$ and a factor $I+A(s)$ with $s$ in the complex span of $D.u$; the rational Lie subspaces defining special sets must contain $D.u$. [Mixed definitions](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean#L168-L243)

### The four conclusions

The [formal statement](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean#L310-L311) combines two qualitative assertions with two effective bounds.

1. **[Pure Zilber–Pink](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean#L97-L106).** For every $n\in\mathbb N$, Lie lattice $L$ of rank $n$, period point $J_0\in\mathbb R^n$ and arithmetic subgroup $\Gamma\leq\mathrm{GL}_n(\mathbb Z)$, the prescribed geometry is well-defined, every subvariety $V$ has finitely many optimal subvarieties, and atypical finiteness holds for every special $S$ containing $V$.
2. **[Mixed Zilber–Pink](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean#L241-L243).** For every $n\in\mathbb N$, mixed datum $D$ of rank $n$, period point $\mu_0\in\mathbb C^n$ and arithmetic subgroup $\Gamma\leq\mathrm{GL}_n(\mathbb Z)$, the corresponding assertions hold for the mixed forms, special sets and orbit relation.
3. **[Pure effective bound](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean#L253-L269).** For size and weight parameters $s,d\in\mathbb N$, the pure bound is $B_{\mathrm{pure}}(s,d)=\operatorname{ack}(22,d+s+1)$.
4. **[Mixed effective bound](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean#L283-L306).** Under the mixed size, index and weight conditions, the corresponding bound is $B_{\mathrm{mixed}}(s,d)=\operatorname{ack}(26,d+s+1)$.

In the pure case, the size condition means $n\leq s$ and $|c_i(j,k)|\leq s$ for every $i,j,k$.
The index condition requires $\Gamma$ to consist of automorphisms and at most $s$ left cosets of $\Gamma$ to cover the automorphism group.

In either effective assertion, the statement quantifies over closed subvarieties $V$ (not merely those already given with a fixed cutoff): it asserts both that there exists a weight bound $d$ cutting out $V$, and that for every weight bound $d$ cutting out $V$, letting $B$ be the indicated Ackermann bound ($B_{\mathrm{pure}}(s,d)$ or $B_{\mathrm{mixed}}(s,d)$), the two conclusions control different aspects of the geometry:

$$
\#\{W:W\text{ is optimal in }V\}\leq B,
$$

and every such $W$ is an irreducible component of a locus cut out in weight at most $B$.
The component qualification matters: the bounded-weight equations need not isolate $W$ from every other component of their common zero locus.

## 2. The Core Mathematical Strategy

The difficulty is uniformity.
For a fixed $T$, one can examine the components of $V\cap T$.
But the special subvarieties $T$ vary, and the defect inequality compares nested subvarieties without restricting how many incomparable optimal subvarieties can occur.
Even a bound on their number would not by itself bound the weights needed to describe them.

The [final proof](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjectureProvedC.lean#L5-L6) uses the reverse implication of `ZilberPink_1.iff` to reduce the entire statement to four arithmetic conditions:

| Mathematical input | Exact Lean proposition |
|---|---|
| Finite-scale matrix differential control | `finite_scale_index.matrix_differential_hypothesis_1` |
| Arithmetic matrix differential control | `ArithmeticMatrix.matrix_differential_hypothesis_1` |
| Polynomial-method genus bound | `PolynomialMethods.genus_bound_core_condition` |
| Arithmetic-algebra genus bound | `ArithmeticAlgebra.genus_bound_core_condition` |

All four inputs come from the same proved arithmetic foundation, `DedekindArithmetic.both`, but they use it in different ways.

**The matrix argument** converts a valuation-subring coordinate criterion into finite-scale differential hypotheses.
Those hypotheses control matrix submodules and homogeneous quotient spans on one side, and valuations under Lie reduction on the other.
The resulting theorem supplies both matrix differential conditions simultaneously, alongside polynomial-degree and absolute-height bounds.

**The genus-bound arguments** use the arithmetic foundation directly.
One specializes a polynomial-method theorem from the Galois-extension estimates.
The other constructs a finite encoding with explicit unit-ratio bounds, then combines it with valuation, integrality, differential-generator and adjoint-triple estimates to establish theta generation.
That generation theorem supplies the remaining arithmetic-algebra condition.

The distinction between the branches is important: the two matrix conditions are projections of one conclusion, whereas the two genus conditions are separate consequences of the same arithmetic input.
None is left as an assumption.

## 3. Step-by-Step Proof Spine

### 1. Put the arithmetic foundation into differential form

The [valuation conversion](../deobfuscated/Arithmetic/project-zilber-pink/src/P/PadicComplexValuationPartialDeriv_M59422.lean#L4) takes a proof $h$ of `ArithmeticDifferentials.FiniteScaleHypotheses` and constructs a proof of `ArithmeticDifferential.FiniteScaleHypotheses`.
Its three entries are exactly `h.valuation_subring_coordinate_criterion`, the numerical witness $24$, and `h.ch`.
Applying this conversion to `DedekindArithmetic.both` gives the precise input required by the matrix argument.

### 2. Derive both matrix conditions together

The [finite-scale matrix theorem](../deobfuscated/Arithmetic/project-zilber-pink/src/P/FiniteScaleMatrixConditions_M91883.lean#L5-L7) applies four constructions to that same differential input.

- The combined matrix-submodule bound supplies the finite-scale matrix differential condition.
- The homogeneous quotient-span criterion supplies the intermediate polynomial condition.
- Polynomial valuation reduction supplies the absolute-height and polynomial-degree conditions.
- Lie reduction supplies the arithmetic matrix differential condition together with pullback, intermediate-polynomial and matrix-submodule conditions.

The [matrix assembly](../deobfuscated/Arithmetic/project-zilber-pink/src/P/AdmissibleMatrixHeightBoundAndComparis_M06008.lean#L5-L12) selects projections `.1.1` and `.2.1` of this conjunction.
These are exactly the first two inputs to the final implication.

### 3. Obtain the polynomial-method genus bound

The [Galois-extension assembly](../deobfuscated/Arithmetic/project-zilber-pink/src/P/EventuallyUniformGaloisEstimate_M08372.lean#L7-L18) specializes `GaloisExtensionBounds_1.polynomial_core_of_finite_scale` to `DedekindArithmetic.both`.
Its conclusion is already the third required proposition, `PolynomialMethods.genus_bound_core_condition`.

The same assembly also establishes residue-model polynomial, integrality and degree-growth, denominator-valuation and filtration conditions.
These are parallel consequences of the arithmetic foundation, not additional hypotheses imposed on the final theorem.

### 4. Control adjoint generating triples

For the fourth input, the [adjoint-triple argument](../deobfuscated/Arithmetic/project-zilber-pink/src/P/PolynomialAndDedekindConditionsOfLifti_M43514.lean#L12-L23) builds two complementary estimates.
First, it applies a polynomial-family relation to absolute-value, polynomial, valued-polynomial and adjoint-weight conditions, obtaining a graded-fraction valuation criterion.
Second, it combines polynomial generation with a valued-polynomial estimate and an intermediate coefficient-valuation condition, obtaining an automorphy bound from section uniqueness.

These conclusions, together with the adjoint-triple polynomial method, are precisely the three adjoint-triple inputs used in theta generation.

### 5. Pass from finite encoding to theta generation

The [lifting theorem](../deobfuscated/Arithmetic/project-zilber-pink/src/P/PolynomialAndDedekindConditionsOfLifti_M43514.lean#L24-L30) starts from a fixed-subfield valuation condition and applies `PolynomialMethods.exists_explicit_unit_ratio_bounds`.
This produces a witness $S$ of `DerivationEmbeddingInvariance` and a proof of the finite-encoding bound for $S$.

That encoding supplies a uniform Galois-measure bound and enters the construction of theta-field generators, differential integrality, prime-field generators and number-field matrix systems.
The proof combines these with the adjoint-triple estimates, analytic-coordinate bounds and growth conditions to construct `ThetaGenerationHypotheses S`.
Several constituent estimates are explicitly promoted with parameters $16$ and $900$.

The final application of `mid` turns theta generation into `ArithmeticAlgebra.genus_bound_core_condition`.
[Specializing to the common arithmetic foundation](../deobfuscated/Arithmetic/project-zilber-pink/src/P/EventuallyUniformGaloisEstimate_M08372.lean#L19) closes the fourth input.

### 6. Recover the full geometric statement

The [exported theorem](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjectureProvedC.lean#L5-L6) passes the two matrix differential results and the two genus-bound results, in that order, to `ZilberPink_1.iff.mpr`.
Its conclusion is `ZilberPinkConjecture.Statement` itself, covering both qualitative assertions and both effective bounds, with **zero open hypotheses**.

## 4. Verification & Reproducibility

| Project | Verified target | Exported theorem | Axiom receipt |
|---|---|---|---|
| `project-zilber-pink` | [`Statements.ZilberPinkConjectureProvedC`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjectureProvedC.lean#L1-L6) | [`ZilberPinkConjectureProofC.statement_proved_2`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjectureProvedC.lean#L5-L6) | [Verified dependencies](../receipts/axioms/project-zilber-pink__ZilberPinkConjectureProvedC.txt) |

The axiom receipt lists exactly `propext`, `Classical.choice` and `Quot.sound`.
No conjectural arithmetic or geometric axiom occurs among the dependencies.

To rebuild from the `project-zilber-pink` root:

```sh
lake build Statements.ZilberPinkConjectureProvedC
```
