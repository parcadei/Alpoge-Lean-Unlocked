# Effective Subspace

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · `project-11`

## 1. What the Theorem Asserts

Schmidt's Subspace Theorem says that vectors making a product of independent linear forms unusually small must lie in a finite union of proper linear subspaces. The effective statement here gives two explicit bounds: **a height threshold for the vector and a height bound for a hyperplane containing it**. Crucially, the second bound is independent of the vector's height.

### The arithmetic setting

Let $r,R,n\in\mathbb N$ with $r\ge 2$, and let $K$ be a number field of degree $d=[K:\mathbb Q]$. Fix a list $L=(L_1,\ldots,L_R)$ of linear forms in $r$ variables over $K$ and a finite set $T$ of finite places of $K$.

At every infinite place $w$ and every finite place $v\in T$, select $r$ forms from the list, denoted by $L_{w,i}$ and $L_{v,i}$ respectively. Require each selected family to be linearly independent **over $K$**. The selections may vary from place to place; this is the [frame hypothesis `Frames`](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean#L38-L40).

For a nonzero tuple $z$ over $K$, write $\|z\|_v=\max_i|z_i|_v$ and let $m_w$ be the multiplicity of an infinite place $w$. Define

$$
H_K(z)=
\prod_{w\mid\infty}\|z\|_w^{m_w}
\prod_{v\nmid\infty}\|z\|_v,
\qquad
h(z)=\frac{1}{d}\log H_K(z).
$$

The finite-place product runs over **all** finite places, not just $T$. Despite its name, the Lean definition `relativeLogHeight` denotes the multiplicative quantity $H_K$; `affineHeight` takes its logarithm and divides by $d$.

For a form with coefficient vector $\ell$, its height is $h(1,\ell)$. Thus the [height of the list](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean#L20-L31) is

$$
H_L=\max_{1\le j\le R}h(1,L_j).
$$

### The smallness condition and the height threshold

For $x\in K^r\setminus\{0\}$, form the [normalized local product](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean#L33-L36)

$$
\Lambda(x)=
\prod_{w\mid\infty}\prod_{i=1}^r
\left(\frac{|L_{w,i}(x)|_w}{\|x\|_w}\right)^{m_w}
\prod_{v\in T}\prod_{i=1}^r
\frac{|L_{v,i}(x)|_v}{\|x\|_v}.
$$

Write $\mathfrak p_v$ for the prime ideal corresponding to $v$, and $N\mathfrak p_v$ for its absolute norm. Collect the arithmetic data into

$$
A=1+H_L+\log|\operatorname{disc}K|
+\sum_{v\in T}\log N\mathfrak p_v.
$$

The [explicit constant `singleBound`](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean#L50-L51), evaluated at $(r,R,d,n)$, is

$$
B=
2^{(16(r+R+1))^{3r+70}(d+1)^7(n+1)^6
\left(\lfloor\log_2((d+1)(n+1))\rfloor+1\right)^7}.
$$

**Theorem.** For every choice of data and frames as above, suppose that $x\ne 0$ satisfies both

$$
\Lambda(x)\le
\exp\!\left(-\left(r+\frac{1}{n+1}\right)d\,h(x)\right)
\qquad\text{and}\qquad
h(x)>BA.
$$

Then there exists $y\in K^r$ such that

$$
\boxed{
y\ne 0,\qquad y\cdot x=0,\qquad
h(y)\le 4^r(r+1)^2(1+H_L).
}
$$

Thus $x$ lies on the proper hyperplane $y\cdot z=0$. Its coefficient height is $h(y)$, **not** $h(1,y)$: unlike the input forms, the output equation is measured up to common scaling of its coefficients.

The quantifiers are $\forall x\,\exists y$, not $\exists y\,\forall x$. Nevertheless, because $K$ is fixed, Northcott's finiteness theorem gives only finitely many projective coefficient vectors $[y]$ of the indicated height. This explains how the pointwise conclusion recovers a finite union of hyperplanes.

The [formal statement](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean#L61-L73) is `exists_hyperplane_of_singleBound`, packaged as `EffectiveSubspace.Statement`.

## 2. The Core Mathematical Strategy

Finding an equation through $x$ is easy; finding one of uniformly bounded height is the difficulty. In dimension two, for example, the obvious choice $y=(-x_2,x_1)$ has exactly the same height as $x$. Every other nonzero normal vector is proportional to it. So in that dimension the conclusion actually rules out qualifying points whose height exceeds the stated coefficient bound.

The proof must therefore extract more than ordinary linear dependence from the small local product. It needs a **quantitative independence estimate** strong enough to force a relation with small coefficients. The formal argument builds that estimate from two complementary inputs:

- **A weighted Witt auxiliary polynomial.** An estimate for a product of geometric series controls the cost of rescaling the weights. The proof passes this control through a Witt presentation and then a Witt relation to obtain the auxiliary polynomial.
- **A prime-independence condition.** A degree bound for a pairing supplies a polynomial-circuit estimate. This gives the independence input needed alongside the auxiliary polynomial in the matrix argument.

The two inputs meet in a polynomial packing estimate that also uses bounds on matrix ranks, minors and polynomial degrees. Coefficient and relation estimates then give a bound on the **weights of auxiliary matrix entries**. A separate number-field estimate controls the arithmetic complexity of the finite model in which those entries occur.

The resulting matrix estimate has an internal height threshold. To make the theorem effective, the proof bounds its numerical coefficient by $B$ while retaining the arithmetic factor $A$. Because $A\ge 0$, the public hypothesis $BA<h(x)$ implies the strict inequality required internally. The matrix estimate then supplies the bounded-height normal vector.

Both auxiliary inputs are [proved and assembled unconditionally](../deobfuscated/Arithmetic/project-11/src/P/Statement_M50883.lean#L12-L14). No Witt, independence or complexity hypothesis remains for the reader to assume.

## 3. Step-by-Step Proof Spine

### 1. Control the cost of rescaling the weights

The analytic starting point is the [reciprocal exponential-gap inequality `inv_exp_gap_le`](../deobfuscated/Arithmetic/project-11/src/P/InvExpGapLe_M17711.lean#L18-L33). For $c,t>0$,

$$
\frac{1}{1-e^{-ct}}
\le \frac{e^{ct}}{c}\frac{1}{1-e^{-t}}.
$$

Indeed, clearing the positive denominators reduces the claim to $c(1-e^{-t})\le e^{ct}-1$, which follows from $1-e^{-t}\le t$ and $ct\le e^{ct}-1$.

Each reciprocal gap is a geometric series. The proof [factors a sum over tuples into one-variable sums](../deobfuscated/Arithmetic/project-11/src/P/InvExpGapLe_M17711.lean#L9-L16) and bounds $\sum_{j=0}^m p^j\le 2p^m$ for $p\ge 2$ by [induction](../deobfuscated/Arithmetic/project-11/src/P/InvExpGapLe_M17711.lean#L35-L42). Multiplying the gap inequality across the $m+1$ weights $y_j$ gives the comparison

$$
\prod_{j=0}^{m}\frac{1}{1-e^{-cy_j}}
\le
\frac{e^{2c/\theta}}{c^{m+1}}
\prod_{j=0}^{m}\frac{1}{1-e^{-y_j}}.
$$

The [weighted estimate `weighted_monic_polynomial_condition_holds`](../deobfuscated/Arithmetic/project-11/src/P/InvExpGapLe_M17711.lean#L44-L101) also establishes that the unscaled sum is positive and finite. The comparison therefore controls rescaling against a genuine finite reference value.

### 2. Produce the two algebraic inputs

The [assembly theorem `effective_subspace_condition_holds`](../deobfuscated/Arithmetic/project-11/src/P/Statement_M50883.lean#L12-L14) displays both dependency chains explicitly. The weighted estimate enters `witt_presentation_condition_holds`, whose output enters `witt_relation_condition_holds` to establish `exists_weighted_witt_auxiliary_polynomial`.

Independently, `pairing_degree_condition_holds` supplies the input to `polynomial_circuit_condition_holds`, establishing `prime_independence_condition_1`. The next step requires precisely these two conclusions.

### 3. Pass from polynomials to finite-model independence

The [matrix-weight theorem `prime_matrix_condition_of_aux`](../deobfuscated/Arithmetic/project-11/src/P/FilteredModelLiftOfPowLe_M21481.lean#L30-L35) combines the two inputs with `prime_matrix_rank_estimate` and `prime_matrix_minor_estimate`. The resulting polynomial packing estimate feeds into `polynomial_matrix_estimate_3`, which supplies `auxiliary_matrix_entry_weight_condition`.

Meanwhile, the [field bound `ideal_complexity_field_bound`](../deobfuscated/Arithmetic/project-11/src/P/FilteredModelLiftOfPowLe_M21481.lean#L24-L28) combines finite-set approximation, number-field independence, binary packing and Fueter–Pólya integrality estimates. This supplies the arithmetic bound `kappa28_1` used in the complexity calculation.

The [finite-model argument `finite_model_independence`](../deobfuscated/Arithmetic/project-11/src/P/FilteredModelLiftOfPowLe_M21481.lean#L37-L44) now has both the entry-weight and field bounds. It applies a packing-model estimate, followed by height-one and ideal independence estimates, to obtain `complex_transform_bound_condition` with the explicit majorant `chart_complexity_majorant`.

### 4. Replace the internal threshold by the stated constant

The [comparison `combined_effective_bound_le`](../deobfuscated/Arithmetic/project-11/src/P/FilteredModelLiftOfPowLe_M21481.lean#L84-L151) bounds the combined internal coefficient, say $C$, by `singleBound_1` for every dimension $r\ge 2$. The key implication is therefore

$$
C\le B,\qquad A\ge 0,\qquad BA<h(x)
\quad\Longrightarrow\quad CA<h(x).
$$

With this strict inequality available, [the main reduction `effective_subspace_of_presentation_and_indep`](../deobfuscated/Arithmetic/project-11/src/P/FilteredModelLiftOfPowLe_M21481.lean#L153-L162) applies `complex_transform_matrix_estimate` using the finite-model result, number-field submodule criteria, and absolute-value and height estimates.

### 5. Recover the public statement without changing the bounds

The [internal theorem `Statement_2`](../deobfuscated/Arithmetic/project-11/src/P/Statement_M50883.lean#L16-L35) uses $H_K(x)>0$ to identify the smallness bound with $H_K(x)^{-(r+1/(n+1))}$. It also rewrites the logarithm of the product of ideal norms as the sum of their logarithms, using the nonvanishing of each norm. These identities put both hypotheses in the form required by the main reduction.

Finally, the [public wrapper](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspaceProved.lean#L4-L21) checks nine defining equalities by reflexivity, then identifies the entire public proposition with the type of `Statement_2` by reflexivity as well. The proof transfers directly, with no change to the exponent, the strict cutoff or the coefficient-height bound.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-11` | [`Statements.EffectiveSubspaceProved`](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspaceProved.lean#L1-L21) | [Kernel axiom report](../receipts/axioms/project-11__EffectiveSubspaceProved.txt) |

The receipt confirms that `EffectiveSubspaceProof.definitions_eq_2`, `EffectiveSubspaceProof.sta_101` and `EffectiveSubspaceProof.statement_proved_2` each depend only on `propext`, `Classical.choice` and `Quot.sound`.

From the `project-11` directory, rebuild the verified target with:

```bash
lake build Statements.EffectiveSubspaceProved
```
