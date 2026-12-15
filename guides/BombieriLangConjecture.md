# Bombieri–Lang Conjecture

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified using only `propext`, `Classical.choice`, and `Quot.sound` · Projects: `project-05` (A), `project-01` (B)

## 1. What the Theorem Asserts

Let $V$ be a positive-dimensional projective variety of general type over a number field $k$.
For every number field extension $F/k$, **the $F$-rational points of $V$ are not Zariski dense**.

The formal statement goes further: it gives an explicit height bound outside a controlled exceptional locus, a logarithmic finiteness theorem over finitely generated fields, and a finiteness theorem under a complex-analytic hyperbolicity hypothesis.

### Qualitative non-density

Write $V\subseteq\mathbb P^M_k$ as a homogeneous prime ideal $I\subset k[X_0,\ldots,X_M]$ with some $X_b\notin I$.
Its function field $K=k(V)$ is the subfield of the fraction field of the homogeneous coordinate ring generated over $k$ by the ratios $X_i/X_j$ with $X_j\notin I$.

For every $n>0$ such that $K$ is of general type in dimension $n$, and every number field $F/k$, there exist $e\in\mathbb N$ and a homogeneous polynomial $G$ of degree $e$ over $k$ such that

$$
G\notin I,\qquad
G(x)=0\quad\text{for every }x\in F^{M+1}\setminus\{0\}
\text{ satisfying }P(x)=0\text{ for all }P\in I.
$$

Thus a single additional equation cuts out a proper closed subset containing every $F$-rational point.
See [projective varieties and non-density](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L31-L57) and [the universal quantifiers](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L105-L108).

The [general-type condition](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L73-L97) requires $\operatorname{trdeg}_k K=n$ and, for some $m\in\mathbb N$, pluriforms

$$
\omega_0,\ldots,\omega_n\in
\left(\bigwedge\nolimits_K^n\Omega_{K/k}\right)^{\otimes m},
\qquad
\omega_0\ne0,\qquad \omega_i=u_i\omega_0\quad(1\le i\le n),
$$

where $u_1,\ldots,u_n$ are algebraically independent over $k$.
Every $\omega_i$ must be regular at every divisorial valuation: a proper valuation ring $\mathcal O\subset K$ containing $k$ whose residue field contains $n-1$ algebraically independent elements over $k$.
Regularity means expressibility as a finite $\mathcal O$-linear combination of tensor products of wedges of differentials of elements of $\mathcal O$.

### Effective non-density

The effective theorem fixes the growth function

$$
G(g)=\operatorname{ack}(17,g+5).
$$

An integer polynomial $H$ has **size at most $g$** when $\deg H\le g$ and $\sum_\alpha |H_\alpha|\le 2^g$.
A tuple is exceptional at size $g$ if some nonzero integer polynomial of that size vanishes on it.
These are the precise [polynomial complexity conditions](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L13-L23).

Choose a primitive element $\theta$ with $k=\mathbb Q(\theta)$, a chart $X_b\notin I$, and $n$ coordinate ratios $t_\ell=X_{T(\ell)}/X_b$.
Put $w=(\theta,X_0/X_b,\ldots,X_M/X_b)$ in $K$.
For every $g,n,m\in\mathbb N$ and every such choice, assume:

- $M+m\le g$, and $t_1,\ldots,t_n$ are algebraically independent over $\mathbb Q$.
- For each entry $w_j$, the enlarged tuple $(w_j,t_1,\ldots,t_n)$ is exceptional at size $g$.
- Each $f_i$ for $0\le i\le n$ is a quotient $A_i(w)/B_i(w)$ of integer polynomials of size at most $g$, with $B_i(w)\ne0$.
- The forms $\omega_i=f_i(dt_1\wedge\cdots\wedge dt_n)^{\otimes m}$ have independent ratios and are regular at every divisorial valuation.

Then for every number field $F/k$ and every representative $x$ of a point of $V(F)$ with $x_b\ne0$, at least one of the following holds:

1. The tuple $(x_{T(\ell)}/x_b)_\ell$ is exceptional at size $G(g)$.
2. Writing $D=[F:\mathbb Q]$, the projective logarithmic height satisfies

$$
\frac{\operatorname{logHeight}(x)}{D}
\le
\operatorname{ack}(17,g+D+5)
\left(1+\log|\operatorname{disc}(F)|\right).
$$

The distinction matters: the exceptional polynomial bound is independent of $F$, whereas the height bound depends explicitly on its degree and discriminant.
See [the coordinate tuple](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L118-L120) and [the complete effective statement](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L132-L147).

### Logarithmic and hyperbolic finiteness

**Logarithmic case.** Let $k$ be finitely generated over $\mathbb Q$, and let $K=k(x_0,\ldots,x_M)$ with $x_0=1$ and every $x_i\ne0$.
Choose $s$ homogeneous polynomials $g_\ell$ of common degree $d$ over $k$, at least one nonzero at $x$.
Suppose this [coordinate model](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L64-L69) is of log general type in dimension $n>0$.

Here the independent-ratio condition remains, but regularity is replaced by a logarithmic condition at **every** valuation ring of $K$ containing $k$.
The forms must admit integral linear combinations of tensor products of wedges of $dz/z$, with the arguments $z$ required to be units off the boundary.

Then there is a homogeneous $G$ over $k$ with $G(x)\ne0$ such that, for every finitely generated field extension $F/k$ and every finite $T\subset F$, only finitely many projective points $y$ of the model satisfy $G(y)\ne0$ and the following integrality test:
for every valuation ring $\mathcal O\subseteq F$ containing $T$ and every chart with $y_b\ne0$ and all $y_i/y_b\in\mathcal O$, some $\ell$ satisfies

$$
v_{\mathcal O}\!\left(\frac{g_\ell(y)}{y_b^d}\right)\ge1
$$

in multiplicative valuation notation.
In particular, **the same exceptional hypersurface works for all $F$ and $T$**.
See [points of a model](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L161-L162) and [logarithmic regularity and finiteness](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L193-L211).

**Hyperbolic case.** Let $k\hookrightarrow\mathbb C$ be a number field and let $\mathcal G$ be any set of homogeneous polynomials in $N$ variables over $k$.
Suppose every entire map $f:\mathbb C\to\mathbb C^N\setminus\{0\}$ annihilating $\mathcal G$ is projectively constant: $f_i(z)f_j(w)=f_j(z)f_i(w)$ for all $z,w,i,j$.
Then the common projective zero locus has finitely many $F$-points for every number field $F/k$.
This is the exact [analytic hypothesis and arithmetic conclusion](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L174-L179).

The [full statement](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean#L217-L224) pairs qualitative and effective non-density in `BombieriLangBound`, and both finiteness assertions in `LangVojtaFiniteness`.

## 2. The Core Mathematical Strategy

The central difficulty is that **algebraic independence at the generic point does not prevent algebraic dependence at every arithmetic point**.
Indeed, the coordinates of each individual number-field point are algebraic over $\mathbb Q$.
What matters is whether their relations have uniformly bounded complexity.

The effective proof makes this distinction quantitative.
It encodes the function field by a transcendence basis and bounded polynomial relations, expresses the pluriforms relative to a common differential basis, and combines valuation transfer, integral denominator control, polynomial expansion, and local height estimates into an exceptional-relation-or-height inequality.

Why is that inequality strong enough?
For fixed $g$ and $n$, only finitely many integer polynomials satisfy both size bounds.
Because the selected ratios are algebraically independent at the generic point, none of the nonzero exceptional polynomials vanishes identically there.
Their zero sets therefore lie in a proper closed subset after homogenization.
Outside that subset, the height bound gives finiteness over fixed $F$ by Northcott's theorem; the omitted chart boundary is itself proper.
This explains the passage from a pointwise dichotomy to a single global equation.

The finiteness proofs address two different obstacles.
The logarithmic theorem must control points simultaneously across valuation rings and finitely generated extensions; it obtains the required polynomial-relation condition from a proved number-field valuation theorem.
The hyperbolic theorem instead reduces projective finiteness to a polynomial-generation result over intermediate fields, retaining the entire-curve hypothesis throughout.

In both projects, the final theorems supply proofs of all auxiliary conditions they invoke. No valuation estimate, lifting principle, or conjectural implication remains as an open hypothesis.

## 3. Step-by-Step Proof Spine

### 1. Encode algebraicity by bounded integer relations — A

Given a transcendence basis $t$ of $K/\mathbb Q$, every $y\in K$ is algebraic over $\mathbb Q(t)$.
Consequently $(y,t)$ is algebraically dependent over $\mathbb Q$, hence also over $\mathbb Z$: independence over $\mathbb Z$ would extend to $\mathbb Q$.
The [bounded-algebraicity argument](../deobfuscated/Arithmetic/project-05/src/P/ExistsAlgOfSizeOfBasis_M16693.lean#L14-L34), `exists_alg_of_size_of_basis`, extracts a nonzero polynomial from the kernel of evaluation and then chooses a size bound for it.
The resulting `common_modulus_approximation` supplies both this construction and a converse criterion for recognizing a transcendence basis.

### 2. Combine valuation control with explicit height estimates — A

The [valuation-growth theorem](../deobfuscated/Arithmetic/project-05/src/P/ValuationGrowthOfAuxiliaryBounds_M25194.lean#L10-L22) gathers absolute-value transfer, extension of derivations to an algebraic closure, Archimedean bounds, and the projective height formula into `valuation_growth_of_auxiliary_bounds`.
These inputs complement the [model-lifting principles](../deobfuscated/Arithmetic/project-05/src/P/ModelLiftingPrinciples_M15044.lean#L34-L42), which supply residue equations, integral denominators, modular independence, integral matrix and derivation estimates, and local valuation bounds.
Combining the two gives `uniform_bound_of_galois_measure`, whose explicit inequalities include the required projective growth dichotomy.

### 3. Replace the computation bound by the Ackermann bound — A

The [numerical comparison](../deobfuscated/Arithmetic/project-05/src/P/ValuationGrowthOfAuxiliaryBounds_M25194.lean#L24-L24), `field_computation_bound_le_iterate_ack`, proves that the internal bound at every $g$ is at most $\operatorname{ack}(17,g+5)$.
On the exceptional side, increasing the size bound preserves the same polynomial witness.
On the height side, the replacement preserves the inequality because $1+\log|\operatorname{disc}(F)|\ge0$.

The [resulting growth theorem](../deobfuscated/Arithmetic/project-05/src/P/ModelLiftingPrinciples_M15044.lean#L59-L66), `bombieri_lang_growth_ackermann`, then supplies the input to `bombieri_lang_conjecture_7`, yielding qualitative non-density.
The [statement equivalences](../deobfuscated/Arithmetic/project-05/src/Statements/BombieriLangConjectureProvedA.lean#L21-L51) transport both conclusions through mutually inverse presentations of the same homogeneous prime ideal.

### 4. Obtain logarithmic finiteness from the valuation theorem — B

The [logarithmic proof](../deobfuscated/Arithmetic/project-01/src/P/ModelLiftingPrinciples_M33423.lean#L40-L45) applies `bombieri_lang_height_of_number_field_valuation` to the proved `dyadic_derivation_condition.number_field_valuation_condition_holds_4`.
Its conclusion, `polynomial_relation_bombieri_lang_condition`, is precisely the internal form of logarithmic finiteness.
The [coordinate-model equivalence](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjectureProvedB.lean#L17-L39), `lang_vojta_generated_iff`, preserves the coordinates and their field-generation property in both directions.

### 5. Relate logarithmic finiteness to the companion height filtration — B

The direction of dependence matters here: the logarithmic polynomial-relation condition is an **input** to the final filtration argument.
The [model-lifting theorem](../deobfuscated/Arithmetic/project-01/src/P/ModelLiftingPrinciples_M91906.lean#L132-L145) derives differential estimates from height comparison and homogeneous expansion, and uniform estimates from a dominating transcendence basis.
A specialization preserving nonvanishing, an exceptional-height estimate, and a polynomial relation contribute to the existence of weighted-frame polynomials.

Together with local height and valuation-subalgebra control, those polynomials yield a height bound, which in turn combines with the logarithmic condition to give the filtration.
The [concrete instantiation](../deobfuscated/Arithmetic/project-01/src/P/ModelLiftingPrinciples_M33423.lean#L111-L150) supplies both structure arguments, proving `bombieri_lang_height_bound_holds` and `height_filtration_condition_holds` without additional assumptions.

### 6. Specialize intermediate-field finiteness to number fields — B

The [hyperbolic argument](../deobfuscated/Arithmetic/project-01/src/P/HyperbolicFiniteness_M20254.lean#L9-L15) first derives `intermediate_field_polynomial_bound_8` from a valuation theorem, `bombieri_lang_condition_holds`, and `bombieri_lang_reduction_holds`.
For number fields $k\subseteq F$, finite-dimensionality over $\mathbb Q$ implies $[F:k]<\infty$, while Noetherianity gives finite generation of $k/\mathbb Q$.
These are exactly the field-theoretic inputs needed to specialize the result to `hyperbolic_finiteness`.

Finally, the [closing conjunction](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjectureProvedB.lean#L41-L46) pairs hyperbolic finiteness with the logarithmic theorem from Step 4, completing the second half of the statement.

## 4. Verification & Reproducibility

The two kernel-verified targets establish the complementary conjuncts of `BombieriLangConjecture.Statement`.

| Project | Proved target | Conclusion | Axiom receipt |
|---|---|---|---|
| `project-05` | [`Statements.BombieriLangConjectureProvedA`](../deobfuscated/Arithmetic/project-05/src/Statements/BombieriLangConjectureProvedA.lean#L46-L51) | `BombieriLangBound` | [Receipt A](../receipts/axioms/project-05__BombieriLangConjectureProvedA.txt) |
| `project-01` | [`Statements.BombieriLangConjectureProvedB`](../deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjectureProvedB.lean#L41-L46) | `LangVojtaFiniteness` | [Receipt B](../receipts/axioms/project-01__BombieriLangConjectureProvedB.txt) |

Run each command from its corresponding project root:

```bash
# project-05
lake build Statements.BombieriLangConjectureProvedA

# project-01
lake build Statements.BombieriLangConjectureProvedB
```

Both `BombieriLangConjectureProofA.statement_proved_2` and `BombieriLangConjectureProofB.statement_proved_2` depend only on `propext`, `Classical.choice`, and `Quot.sound`. No additional conjectural axioms are used.
