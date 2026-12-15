# Class Groups and Fields

> **Verification status:** Lean `v4.34.1` (Mathlib `d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-11`

## 1. What the Theorem Asserts

How many number fields of a given degree can have the same absolute discriminant? How large can the $\ell$-torsion subgroup of an ideal class group be?

For fixed degree and fixed $\ell$, the theorem bounds both quantities by **an arbitrarily small positive power of the absolute discriminant**, with completely explicit constants. It also gives three companion bounds for counting fields, including a Malle-type estimate that captures the permutation structure of the Galois action.

The [formal statement](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean#L137-L138), `ClassGroupsAndFields.Statement`, proves all five estimates simultaneously with two different choices of constants.

### The five inequalities

Let $d,g\in\mathbb N$, and write

$$
\varepsilon=\frac{1}{g+1},\qquad \Delta_K=|\operatorname{disc}(K)|.
$$

For the four field counts, let $\mathcal F_d$ be the set of degree-$d$ subfields of a fixed algebraic closure $\overline{\mathbb Q}$. The formalization counts [actual subfields, not isomorphism classes](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean#L30-L34), and each counting assertion includes both finiteness of the indicated set and the stated upper bound.

For every $m,D,a,\ell\in\mathbb N_{>0}$ and every real $X\ge1$, the [five estimates](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean#L104-L120) are as follows, with constants specified below.

| Estimate | Quantity bounded | Upper bound |
|---|---|---|
| Restricted ramification | Number of $K\in\mathcal F_d$ such that every prime dividing $\Delta_K$ divides $m$ | $C\,m^\varepsilon$ |
| Discriminant multiplicity | Number of $K\in\mathcal F_d$ with $\Delta_K=D$ | $C\,D^\varepsilon$ |
| Nearly linear counting | Number of $K\in\mathcal F_d$ with $\Delta_K\le X$ | $C\,X^{1+\varepsilon}$ |
| Malle-type upper bound | Number of $K\in\mathcal F_d$ with $\Delta_K\le X$ and every nonzero permutation index at least $a$ | $C\,X^{1/a+\varepsilon}$ |
| Class group torsion | $\#\operatorname{Cl}(\mathcal O_K)[\ell]$ for any number field $K$ of degree $d$ | $C_{\mathrm{tor}}\,\Delta_K^\varepsilon$ |

The torsion subgroup consists of the ideal classes $c$ satisfying $c^\ell=1$. Here $\ell$ need not be prime, and the field $K$ need not be presented as a subfield of the chosen algebraic closure.

For the fourth estimate, each $\sigma\in\operatorname{Aut}(\overline{\mathbb Q}/\mathbb Q)$ acts by postcomposition on the $d$ embeddings of $K$ into $\overline{\mathbb Q}$. If its cycles have lengths $r_1,\ldots,r_s$, its [permutation index](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean#L36-L39) is

$$
\operatorname{ind}_K(\sigma)=\sum_{j=1}^s(r_j-1)=d-s.
$$

The precise requirement is that, for every $\sigma$, either $\operatorname{ind}_K(\sigma)=0$ or $\operatorname{ind}_K(\sigma)\ge a$. Thus $a=1$ recovers the unrestricted nearly linear estimate, whereas $a=2$ excludes transpositions and gives the stronger exponent $1/2+\varepsilon$.

### Two explicit choices of constants

Both families use the [base-two exponential tower](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean#L14-L16)

$$
T_0(x)=x,\qquad T_{h+1}(x)=2^{T_h(x)}.
$$

**Five exponentials, with unrestricted degree and torsion order.** Define

$$
F(d,g)=T_5\!\left(2^{7(d+4)^4}(g+1)^6\right).
$$

The [five-exponential family](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean#L129-L133), `CountsFiveExponentials`, takes

$$
C=F(d,g),\qquad C_{\mathrm{tor}}=F((d+1)\ell,g).
$$

There is no requirement that $d\le g$ or $\ell\le g$. In particular, the precision parameter can be chosen independently of the degree and torsion order.

**Six exponentials, with one uniform constant.** The [six-exponential family](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean#L80-L96), `countsSixExponentials`, takes

$$
C=C_{\mathrm{tor}}=T_6\!\left((g+2)^{27}\right).
$$

Here the [field counts require $d\le g$](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean#L53-L64), while the [torsion estimate requires $[K:\mathbb Q]\le g$ and $1\le\ell\le g$](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean#L66-L68). Within those ranges, the same constant works simultaneously for every degree and torsion order.

## 2. The Core Mathematical Strategy

The classical finiteness theorem of Hermite–Minkowski does not control how many fields lie over a *single* discriminant as that discriminant grows. Even a nearly linear bound for the total number of fields up to $X$ would allow large concentrations at exceptional discriminants.

The multiplicity estimate rules out precisely such concentrations. Indeed, summing it over $1\le D\le X$ gives

$$
\sum_{1\le D\le X}\#\{K\in\mathcal F_d:\Delta_K=D\}
\le C\sum_{1\le D\le X}D^\varepsilon
\le C X^{1+\varepsilon}.
$$

The restricted-ramification estimate goes further: it controls fields even when only the permitted prime divisors of the discriminant are prescribed. Taking $m=D$ recovers the multiplicity bound. Neither deduction, however, explains the improved exponent $1/a$ or the bound on class group torsion.

The formal proof brings all five estimates under **one arithmetic polynomial condition**. Its construction has three distinct stages:

1. **Stable lifting.** Polynomial-cover descent combines integral matrix estimates, coefficient and height bounds, Siegel-step estimates, and a uniform bound on prime-residue cardinalities to construct a stable lifting family for a trace congruence at index $7$.
2. **Control at larger indices.** A lifting formula combines that family with polynomial models, evaluation matrices, bihomogeneous height bounds, and multivariate polynomial comparisons. The result is a polynomial bound valid at every index $i\ge8$.
3. **Passage to the common arithmetic condition.** At $i=8$, the polynomial bound supplies the final input to a tangent-matrix criterion involving a Witt transform, alongside an absolute-value comparison and the core criterion.

The resulting condition feeds two different quantitative reductions. One uses a proved height theorem directly; the other first derives an index bound from that theorem and adds a model-lifting principle. This distinction accounts for the two forms of explicit dependence on $d$, $\ell$, and $g$.

Crucially, the height theorem and the arithmetic polynomial condition are both supplied by proofs. Neither remains an open hypothesis of the counting or torsion estimates.

## 3. Step-by-Step Proof Spine

### 1. Construct the stable lifting family at index $7$

The starting point is a trace congruence together with a polynomial size condition. For every auxiliary parameter $b\in\mathbb N$, the theorem [`stable_lift_congruence`](../deobfuscated/Arithmetic/project-11/src/P/HeightBoundOfLogEstimate_M43789.lean#L18-L26) constructs a `StableLiftFamily` for `hom_congruence_of_trace_nondegenerate b 7` and `number_field_polynomial_size_condition_2 b`.

The construction uses `descent_of_polynomial_cover`. Its inputs include integral matrix estimates, separate coefficient and prime bounds from the Siegel step, a uniform prime-residue cardinality bound, and an extension of the polynomial index from an integral polynomial model.

The output is a lifting family rather than a bound at one isolated index. That distinction matters because the next reduction needs a common starting family from which to obtain bounds at larger indices.

### 2. Extend the polynomial bound to every $i\ge8$

The theorem [`arithmetic_polynomial_bound_of_large_index`](../deobfuscated/Arithmetic/project-11/src/P/HeightBoundOfLogEstimate_M43789.lean#L28-L34) applies `stable_lift_formula_reduction` to the family constructed in Step 1.

The reduction also uses a matrix chosen from number-field evaluation data, a polynomial model condition, a substitution bound, and a multivariate lifting criterion. A second lifting input, `stable_lift_of_trace_congruence`, brings in bihomogeneous height bounds for the differential matrix model and polynomial comparisons over intermediate fields.

Together these inputs establish `arithmetic_polynomial_bound_3 b (hom_congruence_of_trace_nondegenerate b i)` for every $b\in\mathbb N$ and every $i\ge8$. The threshold itself is included, which is exactly what the next step requires.

### 3. Apply the tangent-matrix criterion at $i=8$

Specializing the preceding theorem at $i=8$ leaves the auxiliary parameter $b$ arbitrary. The specialization needs only the reflexive inequality $8\le8$, represented by `le_rfl`.

The [Witt-transform criterion](../deobfuscated/Arithmetic/project-11/src/P/HeightBoundOfLogEstimate_M43789.lean#L36-L37), `ProjectiveKobayashiChain.tangent_matrix_conditions.witt_transform_of_linear_independent`, combines this bound with `core_criterion_2` and `absolute_value_comparison_condition_holds_1`.

The result, `arithmetic_polynomial_condition_holds_15`, proves the shared proposition `arithmetic_polynomial_condition_107`. Both counting reductions can now use it without assumption.

### 4. Derive the two tower bounds

The two [quantitative reductions](../deobfuscated/Arithmetic/project-11/src/P/AllCountsWithTowerConst_M40022.lean#L14-L19) differ in how they use the proved height theorem `ArithmeticPolynomials.bombieri_lang_height_conjecture_holds`.

- **Six exponentials:** `all_counts_with_tower_const` passes the height theorem and the common polynomial condition directly to `all_counts_of_field_condition`.
- **Five exponentials:** `counts_five_exponentials` applies `bound_index` to the height theorem, then supplies the resulting index bound, `model_lifting_principles_1`, and the common polynomial condition to `five_exponentials_of_field_condition`.

The five-exponential constant is also [proved computable](../deobfuscated/Arithmetic/project-11/src/P/AllCountsWithTowerConst_M40022.lean#L7-L12) by composing primitive-recursive operations for the tower, powers, products, and sums.

### 5. Close both families and identify the public theorem

The [final arithmetic assembly](../deobfuscated/Arithmetic/project-11/src/P/AllCountsWithTowerConstant_M24334.lean#L6-L9) supplies the proof from Step 3 to both reductions. This produces the unconditional theorems `counts_five_exponentials_1` and `all_counts_with_tower_constant`.

To connect those conclusions to the public statement, [`ClassGroupsAndFieldsProof.definitions_eq_2`](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFieldsProved.lean#L5-L24) checks eighteen defining equalities by reflexivity, including the counting predicates, permutation index, and tower constants.

Finally, [`ClassGroupsAndFieldsProof.sta_101`](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFieldsProved.lean#L27-L29) identifies the public proposition with the conjunction of the two internal theorem types by definitional equality. The theorem [`ClassGroupsAndFieldsProof.statement_proved_2`](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFieldsProved.lean#L31-L33) transports the paired proofs across that equality, leaving **no open mathematical hypotheses**.

## 4. Verification & Reproducibility

A single kernel-verified target establishes both constant families and all five estimates in each family.

| Project | Proved target | Axiom verification |
|---|---|---|
| `project-11` | [`Statements.ClassGroupsAndFieldsProved`](../deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFieldsProved.lean#L1-L33) | [Axiom receipt](../receipts/axioms/project-11__ClassGroupsAndFieldsProved.txt) |

The receipt lists exactly `propext`, `Classical.choice`, and `Quot.sound` for each of the three wrapper declarations. No additional conjectural axioms occur.

To rebuild the verified target from the `project-11` project root:

```bash
lake build Statements.ClassGroupsAndFieldsProved
```
