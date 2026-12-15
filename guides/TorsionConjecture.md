# Torsion Conjecture

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-01`

## 1. What the Theorem Asserts

The number of rational torsion points on an abelian variety over a number field is bounded solely by the dimension of the variety and the degree of the field. The bound is explicit, polynomial in the field degree for fixed dimension, and extends to a larger set of geometric torsion points.

### The uniform bound

Fix an algebraic closure $\overline{\mathbb Q}$ of $\mathbb Q$. For every $g,d\in\mathbb N$, every number field $\mathbb Q\subseteq K\subseteq\overline{\mathbb Q}$, and every abelian variety $A/K$ satisfying

$$
[K:\mathbb Q]\le d,\qquad \dim A\le g,
$$

the theorem gives

$$
\boxed{\#A(K)_{\mathrm{tors}}\le B(g,d)},
\qquad
B(g,d)=(C_g\,d)^{C_g},
\qquad
C_g=\operatorname{ack}(6,g+9).
$$

Here $\operatorname{ack}$ is Lean's [Ackermann function as used in the bound](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjecture.lean#L39-L45). The same integer $C_g$ controls both the multiplicative factor inside the power and the exponent. In particular, neither the height of $A$ nor the discriminant of $K$ appears in the estimate.

The [formal definition of an abelian variety](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjecture.lean#L13-L31) is a proper, geometrically integral group scheme over $\operatorname{Spec}K$. Its dimension is the topological Krull dimension of the underlying scheme, expressed as a natural number. Its $R$-points are morphisms $\operatorname{Spec}R\to A$ over $\operatorname{Spec}K$ for the specified ring map $K\to R$.

### The stronger geometric bound

The second bound uses an intrinsic notion of CM algebraicity. An element $x\in\overline{\mathbb Q}$ satisfies the predicate `IsCM` precisely when

$$
\exists y\in\overline{\mathbb Q}\quad
\forall e:\overline{\mathbb Q}\hookrightarrow\mathbb C,\qquad
e(y)=\overline{e(x)}.
$$

The order of the quantifiers matters: **one algebraic number $y$ must realize complex conjugation simultaneously under every embedding**.

Write $M$ for the set of all such $x$, and let

$$
H_K=\{\sigma\in\operatorname{Aut}_K(\overline{\mathbb Q}):
\sigma(x)=x\ \text{for every }x\in M\}.
$$

Under exactly the same hypotheses on $g,d,K,A$, the theorem also proves

$$
\boxed{\#\bigl(A(\overline{\mathbb Q})_{\mathrm{tors}}^{H_K}\bigr)
\le B(g,d)}.
$$

Because $H_K$ is a subgroup of the absolute Galois group of $K$, its fixed points include the rational torsion points. The stronger assertion therefore controls torsion under a weaker invariance requirement. It does **not** require $A$ to have complex multiplication.

The [two cardinality inequalities](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjecture.lean#L59-L72) use extended natural cardinality, so each inequality proves finiteness as well as the numerical bound.

Finally, the [CM-field assertion](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjecture.lean#L74-L75) proves that $M$ contains every root of unity and every element of every totally real or CM number field inside $\overline{\mathbb Q}$. The [full theorem](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjecture.lean#L81-L86) is the conjunction of this assertion with both uniform torsion bounds.

## 2. The Core Mathematical Strategy

The classical distinction is between **finiteness for a given variety** and **uniformity across all varieties**. Knowing that each $A(K)_{\mathrm{tors}}$ is finite does not bound its size as $A$ and $K$ vary. Even an explicit estimate involving the height of $A$ would leave an uncontrolled parameter.

The proof addresses that difficulty by constructing a finite system in which the arithmetic information needed to bound torsion can be compared against a single numerical scale. Three features of the construction are particularly revealing.

- **Periods make the group law accessible to coordinates.** Complex uniformization represents the kernel of an additive map by integral combinations of period columns. Meanwhile, finite generation of the polynomial relations among coordinate functions reduces conjugacy control to finitely many algebraic coefficients.
- **Residue matrices connect polynomial relations to analytic estimates.** The proof establishes matrix conditions over residue structures, then uses them to obtain differentiation bounds, valuation reduction, number-field absolute-value estimates, and compatibility of even theta data.
- **Differential generating systems connect those estimates back to points.** For a pair of abelian varieties, the proof constructs differential data and obtains a Lie-word estimate with a component specifically suited to the arithmetic scheme theorem. That theorem converts the component and a numerical power bound into the required torsion inequalities.

The decisive numerical step is that the auxiliary scale $R$ can be chosen from $g$ alone. The valuation estimates at that scale, including a nested estimate needed to control a power, fit inside $(C_gd)^{C_g}$. Thus the auxiliary analytic and arithmetic data do not survive as parameters in the conclusion.

The proof actually establishes a conjunction of results for a **pair** $(A,B)$ of abelian varieties. Taking $B=A$ recovers the desired torsion component. The CM-field assertion is proved separately and also supplies a rational-point implication used in that conjunction. All inputs are discharged: **no conjectural hypotheses remain**.

## 3. Step-by-Step Proof Spine

### Step 1. Obtain finite control of conjugation and periods

Start with complex coordinate functions $f$ satisfying the required lattice and equivariance conditions. Their polynomial relations over the algebraic coefficient field form an ideal. By Noetherianity, finitely many relations generate it.

The proof collects the coefficients of those generators into a finite set. An automorphism of $\mathbb C$ fixing the embedded coefficients preserves the generating relations, hence all their polynomial consequences. This is the mechanism behind [finite conjugacy control](../deobfuscated/Arithmetic/project-01/src/P/ExistsPreimageOfAlgebraic_M62269.lean#L22-L35).

To incorporate addition, the [triple-product construction](../deobfuscated/Arithmetic/project-01/src/P/ExistsPreimageOfAlgebraic_M62269.lean#L37-L44) uses coordinates of the form

$$
f_i(z_1)\,f_j(z_2)\,f_k(z_1+z_2).
$$

The three arguments record two inputs and their sum. The module then establishes [abelian uniformization over a number field](../deobfuscated/Arithmetic/project-01/src/P/ExistsPreimageOfAlgebraic_M62269.lean#L57-L58) and proves a [period-lattice existence theorem](../deobfuscated/Arithmetic/project-01/src/P/ExistsPreimageOfAlgebraic_M62269.lean#L80-L125).

More precisely, for each dimension $g$, the [period-lattice statement](../deobfuscated/Arithmetic/project-01/src/P/ExistsPreimageOfAlgebraic_M62269.lean#L13-L17) constructs an example of dimension $g$, an additive map $u$ into its Witt-coordinate lift, and complex $g\times g$ matrices $\Omega,N$ with $\det N\ne0$ such that

$$
u(Nv)=0
\quad\Longleftrightarrow\quad
v=\Omega m+n
\quad\text{for some }m,n\in\mathbb Z^g.
$$

Thus the kernel, after an invertible change of coordinates, is described by integral combinations of the columns of $[\Omega\mid I_g]$.

### Step 2. Derive analytic and valuation estimates from matrix conditions

The [polynomial and modular constructions](../deobfuscated/Arithmetic/project-01/src/P/ComapTrivialOrDiscrete_M29306.lean#L58-L66) begin with an integer-to-rational matrix result. From the resulting polynomial condition, the proof derives residue-matrix conditions and spanning families subject to power bounds.

Those conditions have several uses. Together they yield an analytic differentiation principle through a determinant bound for paired frames. A separate modular condition supplies arithmetic specialization through derivatives of addition formulas. The residue conditions also yield a valuation-extension result through linear dependence under a minimal-polynomial degree bound.

The [next group of estimates](../deobfuscated/Arithmetic/project-01/src/P/ComapTrivialOrDiscrete_M29306.lean#L67-L78) establishes valuation reduction from a rare-residue-error estimate and derives a number-field absolute-value condition from arithmetic data. Combining valuation reduction with residue matrices, differential continuity, and finite-fiber closure then gives the even-theta compatibility result.

### Step 3. Supply the geometric and CM inputs

The [geometric assembly](../deobfuscated/Arithmetic/project-01/src/P/ComapTrivialOrDiscrete_M29306.lean#L93-L108) supplies arithmetic models, number-field geometry, a Galois weight pairing, and the arithmetic scheme condition that will ultimately produce the torsion bound. Polynomial elimination over intermediate fields also supplies geometric-field conditions and continuity for parametrized polynomial data.

In the same module, the [CM-field theorem](../deobfuscated/Arithmetic/project-01/src/P/ComapTrivialOrDiscrete_M29306.lean#L99-L100) proves `CMFieldProperties_1`. It immediately yields the rational-point implication required later, so this auxiliary implication is a consequence of a proved theorem rather than an additional assumption.

The resulting [finite-system structure](../deobfuscated/Arithmetic/project-01/src/P/FiniteSystemHypotheses_M84879.lean#L12-L32) specifies twenty inputs, including theta filtration, valuation extension, polynomial and differential bounds, geometric-field properties, and the arithmetic scheme condition.

### Step 4. Absorb the auxiliary bounds into the Ackermann estimate

For readability, write $V_j(R,t)$ for the auxiliary quantity `exists_uniform_valuation_bound_of_is_algebraic j R t`. The [numerical comparison theorem](../deobfuscated/Arithmetic/project-01/src/P/FiniteSystemHypotheses_M84879.lean#L63-L64) shows that, under the finite-system and scale conditions,

$$
V_{99}(R,d)\le B(g,d)
\quad\Longrightarrow\quad
\begin{cases}
V_{61}(R,d)\le B(g,d),\\
V_1\bigl(R,V_{61}(R,d)\bigr)\le B(g,d).
\end{cases}
$$

The nested inequality is important because the final argument needs more than a bound on $V_{61}$ itself. It needs a bound on a power whose exponent is the cardinality of a polynomial-map indexing family attached to $\dim A$.

The [final numerical comparison](../deobfuscated/Arithmetic/project-01/src/P/FiniteSystemHypotheses_M84879.lean#L111-L123) chooses $R$ from $g$ and establishes precisely that power bound. Writing $m_A$ for the cardinality of `NumberFieldEmbeddings_1.polynomial_map_family_condition` at $\dim A$, it obtains

$$
V_{61}(R,d)^{m_A}\le B(g,d).
$$

### Step 5. Pass from differential data to torsion points

With the scale fixed, the proof uses differential generating systems $\Phi,\Phi'$ for $A,B$ and applies the [Lie-word functional theorem](../deobfuscated/Arithmetic/project-01/src/P/FiniteSystemHypotheses_M84879.lean#L47-L48). Its output includes parameters $k,r,c$, their required constraints, and a collection of estimates denoted by $P$.

The [concluding construction](../deobfuscated/Arithmetic/project-01/src/P/FiniteSystemHypotheses_M84879.lean#L117-L130) now separates the torsion argument from the companion conclusions. For torsion, it applies the arithmetic scheme condition to $(A,A)$, using $\Phi$, the numerical power bound, and the component `P.tor`. The result, called `T`, is exactly the torsion assertion needed for $A$.

The other components supply arithmetic-model and number-field-geometric conclusions. The proof also applies the CM-derived rational-point implication to `T`, completing the stronger two-variety theorem.

### Step 6. Recover the public theorem

The [statement wrapper](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjectureProved.lean#L8-L30) identifies the public and internal base fields, bound, and CM predicates by definitional equality. Its mutually inverse conversions of abelian varieties preserve the group scheme, properness, and geometric integrality unchanged.

Consequently, the [public torsion assertion is equivalent to the internal clause](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjectureProved.lean#L32-L36). The proof [sets $B=A$ and selects the torsion component](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjectureProved.lean#L38-L39) of the stronger theorem.

Finally, [the closing declaration](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjectureProved.lean#L41-L45) combines `TorsionPoints_1.exists_galois_extension_of_solution` with `TorsionPoints_1.differential_membership_iff`, proving the full conjunction `TorsionConjecture.Statement`.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-01` | [`Statements.TorsionConjectureProved`](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjectureProved.lean#L1-L47) | [Verified dependencies](../receipts/axioms/project-01__TorsionConjectureProved.txt) |

Rebuild the verified target from the `project-01` project root:

```bash
lake build Statements.TorsionConjectureProved
```

The final theorem [`TorsionConjectureProof.statement_proved_2`](../deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjectureProved.lean#L44-L45) and all five helper theorems in the wrapper depend only on `propext`, `Classical.choice`, and `Quot.sound`. No additional axioms or unproved conjectures are required.
