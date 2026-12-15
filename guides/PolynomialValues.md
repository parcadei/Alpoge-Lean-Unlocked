# Polynomial Values

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project `project-07`

## 1. What the Theorem Asserts

How many distinct values can a polynomial bounded below on $\mathbb Z^2$ assume in an interval of length $2N$? And if restricting the lattice to a sector allows a polynomial to enumerate the natural numbers bijectively, what does that force about the polynomial and the sector?

The theorem gives a quantitative sparsity bound on the full lattice and two rigidity results on sectors. Throughout, $\mathbb N=\{0,1,2,\ldots\}$.

### A. Sparsity on the full integer lattice

Let $f\in\mathbb Q[X,Y]$ and write $V_f=f(\mathbb Z^2)\subseteq\mathbb Q$. Suppose that $V_f$ is bounded below. Then there exists a constant $C\in\mathbb R$, depending on $f$, such that for every real $N\ge 2$,

$$
\#\bigl(V_f\cap[-N,N]\bigr)
\le \frac{CN}{\sqrt{\log N}}.
$$

The estimate counts **distinct rational values**, not their representations. No assumption that $f$ takes integer values is needed.

The [formal counting predicate `LandauFew`](../deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValues.lean#L13-L22) imposes this bound on every finite subset $T\subseteq V_f\cap[-N,N]$. This is equivalent to the displayed formulation: clearing the coefficients' denominators gives an integer $D>0$ with $V_f\subseteq D^{-1}\mathbb Z$, so the intersection itself is finite.

In particular, the number of attained values is $o(N)$. Thus no such polynomial can attain every natural number.

### B. Rigidity on angular sectors

For real angles $s<t$, define the closed sector

$$
S(s,t)=
\{(r\cos\theta,r\sin\theta):r\ge 0,\ s\le\theta\le t\}.
$$

For every $f\in\mathbb R[X,Y]$, the [arbitrary-sector theorem `DegreeTwo`](../deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValues.lean#L38-L43) asserts that

$$
f:\mathbb Z^2\cap S(s,t)\xrightarrow{\;\sim\;}\mathbb N
\quad\Longrightarrow\quad
\deg_{\mathrm{tot}}f=2.
$$

Both boundary rays and the origin are included. There is no upper bound on $t-s$ and no rationality assumption on either ray.

For the more specific sector

$$
W_\alpha=\{(x,y)\in\mathbb N^2:y\le\alpha x\},
$$

the [positive-slope theorem `SectorPacking`](../deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValues.lean#L29-L31) asserts that for every real $\alpha>0$ and every $f\in\mathbb R[X,Y]$,

$$
f:W_\alpha\xrightarrow{\;\sim\;}\mathbb N
\quad\Longrightarrow\quad
\deg_{\mathrm{tot}}f=2
\quad\text{and}\quad
\alpha\in\mathbb Q.
$$

Here rationality is a **conclusion**, not a hypothesis. In both bijections, the codomain is the set of natural numbers embedded in $\mathbb R$.

The [complete proposition `PolynomialValues.Statement`](../deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValues.lean#L47-L54) is `FewValues ∧ Sectors`, where `Sectors` is itself the conjunction of the two rigidity results.

## 2. The Core Mathematical Strategy

### Count values rather than representations

The first obstacle is that a bound on $|f(x,y)|$ need not bound either coordinate. For example, $f(X,Y)=(X-Y)^2$ vanishes along the entire integer diagonal. Even the single value $0$ therefore has infinitely many representations, although the number of distinct values up to $N$ is only $\lfloor\sqrt N\rfloor+1$.

The proof separates these two counting problems. Its [binary-polynomial principles](../deobfuscated/Arithmetic/project-07/src/P/ModelLiftingPrinciples_M00790.lean#L59-L114) bring together results on polynomial values, including range and counting bounds, covering and density estimates, and finite-family and projective forms of Dirichlet approximation. The resulting arithmetic theorem takes two further inputs: an elimination statement and a uniform sharp Mordell bound.

Both inputs are proved. The [arithmetic reductions](../deobfuscated/Arithmetic/project-07/src/P/ExistsSectionDerivativeMatrix_M05948.lean#L8-L10) obtain the first from arithmetic bounds associated with an effective Faltings-coset bound, and the second from a lifting theorem for integral points. With these inputs supplied, the arithmetic theorem yields the precise $N/\sqrt{\log N}$ estimate as one of four simultaneous conclusions.

### Separate the geometry of the domain from the arithmetic of the values

On a sector, bijectivity provides information unavailable in the general counting problem: for every real $N\ge 0$, exactly $\lfloor N\rfloor+1$ lattice points in the sector have values in $[0,N]$. The question is which polynomial growth patterns can sustain that exact count.

The catch is that the sector may have irrational boundary directions. The proof therefore describes its **rational points** without assuming that its boundary rays are rational. On a narrow sector, two oriented determinants test membership; on a wider sector, finitely many such descriptions suffice.

This geometric description feeds into a separate arithmetic argument. The [degree proof](../deobfuscated/Arithmetic/project-07/src/P/DegreeTwo_M06320.lean#L9-L28) combines growth, range and density bounds with a valuation-extension estimate and a classification of polynomial values. For the positive-slope sector, the [stronger classification principles](../deobfuscated/Arithmetic/project-07/src/P/ModelLiftingPrinciples_M10756.lean#L16-L29) also incorporate finiteness, integrality and discriminant properties, yielding rationality of the slope alongside the degree constraint.

## 3. Step-by-Step Proof Spine

### 1. Establish the two shared arithmetic inputs

The [reduction module](../deobfuscated/Arithmetic/project-07/src/P/ExistsSectionDerivativeMatrix_M05948.lean#L8-L10) proves exactly the two propositions required by the subsequent arguments:

- **Elimination.** Applying `modular_independence_reduction` to `w_arith.VojtaEffective_1.Closed_1.arithmetic_bounds_of_faltings_coset_bound` gives `exists_section_derivative_matrix : elimination_value`.
- **Uniformity.** Applying `auxiliary_condition_18` to `w_arith.IntegerIntegral.stable_lift_of_fibre_and_high` gives `stable_lift_of_fibre_and_high : exists_uniform_sharp_mordell_bound`.

These are proved theorems, not additional conjectures on which the final results remain conditional.

### 2. Extract the full-lattice counting theorem

With those inputs available, the [four-part arithmetic theorem](../deobfuscated/Arithmetic/project-07/src/P/ModelLiftingPrinciples_M00790.lean#L113-L114), `independence_bounds_of_model_lifting_jump`, yields

`NotOntoNat_1 ∧ FewIfBelow_1 ∧ PairingUnique_1 ∧ NoIntPairing_1`.

The desired estimate is the second conjunct. The [projection `few_if_below`](../deobfuscated/Arithmetic/project-07/src/P/NotOntoNat_M03983.lean#L6-L12) selects it directly, so the quantitative bound does not have to be recovered from a weaker non-surjectivity result.

### 3. Replace angular membership by determinant inequalities

For $0<b-a<\pi$, put $u_\theta=(\cos\theta,\sin\theta)$. The [cross-product criterion](../deobfuscated/Arithmetic/project-07/src/P/ExistsPrimitivePolynomialPresentation_M54497.lean#L35-L44) establishes

$$
z\in S(a,b)
\iff
\det(u_a,z)\ge 0
\quad\text{and}\quad
\det(z,u_b)\ge 0.
$$

Indeed, when $z=r u_\theta$, the two determinants are $r\sin(\theta-a)$ and $r\sin(b-\theta)$. Their signs express which side of each boundary line contains $z$. The restriction $b-a<\pi$ ensures that the two half-planes select the intended wedge.

For $0<t-s\le 1$, the [narrow-sector theorem `sector_prime_sum_parameters`](../deobfuscated/Arithmetic/project-07/src/P/ExistsPrimitivePolynomialPresentation_M54497.lean#L159-L160) supplies the arithmetic description `PrimeSumParameters_1` for $S(s,t)\cap\mathbb Q^2$.

### 4. Extend the description to every positive angular width

For $s\le m\le t$, the sector decomposes as

$$
S(s,t)=S(s,m)\cup S(m,t).
$$

The [two union lemmas](../deobfuscated/Arithmetic/project-07/src/P/ExistsPrimitivePolynomialPresentation_M54497.lean#L9-L33) show both that this geometric identity holds and that the arithmetic descriptions combine by concatenating their finite lists of parameters. Overlap along the common ray causes no difficulty because membership is expressed by existence of a suitable list entry.

The [induction `prime_sum_parameters_sector`](../deobfuscated/Arithmetic/project-07/src/P/ExistsPrimitivePolynomialPresentation_M54497.lean#L200-L219) now handles widths $t-s\le n+1$ for $n\in\mathbb N$. Whenever the width exceeds one radian, it splits at $m=s+1$ and applies the induction hypothesis to the remainder. Choosing a natural number above $t-s$ gives `mat_100 : CutOutInWeight_1`, the geometric input for arbitrary sectors.

### 5. Combine the arithmetic estimates to force degree two

The [proof of `degree_two`](../deobfuscated/Arithmetic/project-07/src/P/DegreeTwo_M06320.lean#L9-L28) makes the dependencies particularly explicit:

1. The elimination input gives a Galois-tower result for constant periods. Together with rational-block and growth information, it supplies submodule, global and density conditions.
2. Those conditions combine with range, counting, covering and pairing estimates to give a polynomial-value lower bound. A growth bound and uniformity results then turn that lower bound into the hypothesis needed for valuation control.
3. The covering result also supplies support information. Combining it with the Laurent-degree subgroup condition gives a region estimate, which enters the valuation-extension bound.
4. That valuation bound supplies the signed-value condition. The proof combines it with the classification estimate, a comparison result and a criterion involving valuation congruences at fixed coordinates. The uniform sharp Mordell bound supplies the remaining binary-value reduction.

The final application of `polynomial_value_condition_holds` brings these arithmetic conclusions together with the sector description from Step 4, yielding total degree exactly two.

### 6. Recover rational slope and transfer both results to the public statements

For the positive-slope wedge, the [proof of `sector_packing`](../deobfuscated/Arithmetic/project-07/src/P/ModelLiftingPrinciples_M10756.lean#L16-L29) applies the sector principles' `top` theorem to the binary-polynomial principles and both arithmetic inputs from Step 1. Its conclusion gives degree two and excludes irrational $\alpha$ simultaneously.

Finally, [wrapper A](../deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValuesProvedA.lean#L10-L17) transfers `few_if_below`, while [wrapper B](../deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValuesProvedB.lean#L10-L16) pairs `degree_two` with `sector_packing`. In each wrapper, the equality `sta_101` holds by definition (`rfl`). Thus the proved propositions agree exactly with the public statements, with no outstanding arithmetic or geometric hypotheses.

## 4. Verification & Reproducibility

| Build target | Exported theorem | Proved proposition | Axiom receipt |
|---|---|---|---|
| [`Statements.PolynomialValuesProvedA`](../deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValuesProvedA.lean#L15-L17) | `PolynomialValuesProofA.statement_proved_2` | `PolynomialValues.FewValues` | [Receipt A](../receipts/axioms/project-07__PolynomialValuesProvedA.txt) |
| [`Statements.PolynomialValuesProvedB`](../deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValuesProvedB.lean#L14-L16) | `PolynomialValuesProofB.statement_proved_2` | `PolynomialValues.Sectors` | [Receipt B](../receipts/axioms/project-07__PolynomialValuesProvedB.txt) |

Both exported theorems depend exclusively on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. Together they prove both conjuncts of `PolynomialValues.Statement`.

Rebuild both targets from the `project-07` project root:

```bash
lake build Statements.PolynomialValuesProvedA Statements.PolynomialValuesProvedB
```
