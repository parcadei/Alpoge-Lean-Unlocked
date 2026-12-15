# Szpiro Conjecture

> **Verification status:** Lean `v4.34.1` (Mathlib `d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Projects: `project-05`, `project-10`

## 1. What the Theorem Asserts

How large can the minimal discriminant of an elliptic curve be if its conductor is known? Szpiro's conjecture predicts that the discriminant grows at most like the sixth power of the conductor, up to an arbitrarily small increase in the exponent.

The formal statement [`SzpiroConjecture.Statement`](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean#L175-L191) has three conjuncts: an explicit inequality over number fields (`OverField`), computability of its constant (`ConstantComputable`), and a simultaneous bound on three Weierstrass invariants over the rationals (`OverRationals`).

### The explicit constants

Both inequalities use the same [base-two exponential tower and its two specializations](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean#L11-L23). For $h,x\in\mathbb N$, put

$$
T_0(x)=x,\qquad T_{h+1}(x)=2^{T_h(x)}.
$$

The two constants are

$$
\operatorname{integerConstant}(n)=T_3(12n+90),
\qquad
\operatorname{sharpConstant}(d,n)=T_{100(d+1)}(d+n).
$$

The distinction matters: the rational bound uses a tower of fixed height three, whereas the height of the number-field tower grows linearly with the field degree.

### Over number fields

Let $d,m\in\mathbb N$, let $F$ be any number field with $[F:\mathbb Q]=d$, and let $W/F$ be a Weierstrass equation with $\Delta(W)\ne0$. No globally minimal equation over $F$ is required.

At each nonzero prime ideal $v$ of $\mathcal O_F$, let $\delta_v$ be the least discriminant valuation among integral models obtained from $W$ by a change of variables over $F$. Let $f_v^{\mathrm{tame}}$ denote the tame conductor exponent: $0$, $1$, or $2$ for good, multiplicative, or additive reduction, respectively. The [local definitions and normalized logarithmic sums](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean#L39-L63) give

$$
\operatorname{logMinDisc}(W)=\frac1d\sum_v\delta_v\log Nv,
\qquad
\operatorname{logTameCond}(W)=\frac1d\sum_v f_v^{\mathrm{tame}}\log Nv,
$$

where $Nv=|\mathcal O_F/v|$. Writing $D_F$ for the field discriminant, the [number-field inequality](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean#L79-L87) is

$$
\boxed{
\operatorname{logMinDisc}(W)
\le
\left(6+\frac1{m+1}\right)
\left(\operatorname{logTameCond}(W)+\frac{\log|D_F|}{d}\right)
+C(d,m).
}
$$

The additive constant is explicit:

$$
C(d,m)=7\,T_{100(d+1)}(d+36m+40)+72.
$$

In particular, the same constant works for **every field of degree $d$** and every admissible equation over it. The [computability conjunct](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean#L175-L179) additionally proves that $(d,m)\mapsto C(d,m)$ is computable as a function $\mathbb N^2\to\mathbb N$.

### Over the rationals

Let $n\in\mathbb N$ and let $W/\mathbb Z$ be a Weierstrass equation with $\Delta\ne0$. Assume it is [globally minimal](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean#L31-L33): every integral equation obtained by a rational change of variables has absolute discriminant at least $|\Delta(W)|$.

Here the conductor $N$ is defined through [local Tate forms and Ogg's component-count formula](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean#L148-L160). At each prime $p$, the definition takes the infimum of the admissible natural numbers $f$ satisfying

$$
f+m(\kappa)=v_p(\Delta(W_p))+1,
$$

where $W_p$ is an integral $p$-adic model in Tate form of Kodaira type $\kappa$, and $m(\kappa)$ is its component count. The resulting exponents $f_p$ give $N=\prod_p p^{f_p}$.

Set

$$
\varepsilon=\frac1{n+6},
\qquad K=T_3(12(n+5)+90),
\qquad B=6\left(K(36N)^{1+\varepsilon}\right)^{1/(2(1-5\varepsilon))}.
$$

For every real $B$ equal to this expression, the [rational theorem](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean#L170-L186) asserts

$$
\boxed{\max\{|c_4|^3,\;c_6^2,\;1728|\Delta|\}\le B^{12}.}
$$

The shift by five ensures $0<\varepsilon\le1/6<1/5$. It also makes the limiting exponent transparent: the power of $N$ in $B^{12}$ is

$$
\frac{6(1+\varepsilon)}{1-5\varepsilon}
=6+\frac{36}{n+1}.
$$

Thus the exponent approaches six while the bound controls all three invariants, not just the discriminant.

## 2. The Core Mathematical Strategy

The obstacle is already visible at a prime of multiplicative reduction of type $\mathrm I_r$. The minimal discriminant records the full integer $r$, but the conductor records only $1$. Consequently, knowing the conductor does not give a useful prime-by-prime upper bound on discriminant multiplicities. The missing constraint must come from global arithmetic.

The classical bridge to ABC is the Weierstrass identity

$$
c_4^3-c_6^2=1728\Delta.
$$

This places a cube, a square, and the discriminant in one additive relation. An ABC inequality controls the size of the terms in such a relation through their prime support. The catch is that common prime factors and changes of integral model must be accounted for before that support can be compared with the conductor.

The formal proofs carry out this comparison by two distinct routes:

- **Number fields.** A sharp ABC inequality with degree-dependent constants feeds into a Weierstrass ideal-theoretic transfer. The transfer produces both the minimal-discriminant estimate and a height estimate for the $j$-invariant, with the same transformed constant. A separate primitive-recursion argument proves that this constant is computable.
- **Rationals.** Integral changes of variables and discriminant valuation estimates supply the local reduction data needed for conductor positivity and divisibility. A prime-wise estimate and a proved natural-number ABC inequality then yield the simultaneous invariant bound.

In both routes, the ABC inequality is a **proved input**, not an outstanding hypothesis. The final theorems retain only the field, curve, minimality, and parameter conditions stated above.

## 3. Step-by-Step Proof Spine

### 1. Supply the sharp number-field ABC estimate

The arithmetic starting point is [`sharp_abc_reciprocal_bound`](../deobfuscated/Arithmetic/project-05/src/P/EtaleSolutionOfDegreeStep_M15099.lean#L16-L22). For every $d,n\in\mathbb N$, it obtains the sharp inequality at parameter $1/(n+1)$ with constant $T_{100(d+1)}(d+n)$ from `exists_symplectic_action_with_shift.abc_core_estimate`.

The estimate is available at every reciprocal parameter, so the elliptic-curve transfer can request the finer index $n=36m+40$ needed for the final exponent $6+1/(m+1)$.

### 2. Transfer the ABC estimate to elliptic curves

The transfer theorem [`number_field_integrality_holds_1`](../deobfuscated/Arithmetic/project-05/src/P/NumberFieldDegreeHypothesisHolds_M18111.lean#L54-L55) derives the required implication from `weierstrass_number_field_ideal_condition`. This is where the ideal-theoretic conditions on Weierstrass models enter the passage from ABC to elliptic-curve invariants.

Applying the transfer to the sharp reciprocal estimate gives [`sharp_szpiro_and_j_invariant_height_field_bounds`](../deobfuscated/Arithmetic/project-05/src/P/SzpiroConstantConditionInitialGrowthBo_M52474.lean#L44-L47). Both conclusions use the transformation

$$
A(d,n)\longmapsto 7A(d,36m+40)+72.
$$

Taking the first conclusion gives precisely the required discriminant bound; the companion $j$-height estimate is not needed for the public statement.

### 3. Prove computability and identify the public field theorem

The proof of [`primrec_tower`](../deobfuscated/Arithmetic/project-05/src/P/EtaleSolutionOfDegreeStep_M15099.lean#L24-L30) identifies $T_h(x)$ with the $h$-fold iterate of $y\mapsto2^y$ applied to $x$. Primitive recursion therefore handles the tower even when its height is itself an input.

Composition with $(d,n)\mapsto(100(d+1),d+n)$ gives [`primrec_sharp_constant`](../deobfuscated/Arithmetic/project-05/src/P/EtaleSolutionOfDegreeStep_M15099.lean#L41-L44). The computability result [`ConstantComputable_1`](../deobfuscated/Arithmetic/project-05/src/P/ComputableRationalFieldBound_M25538.lean#L76-L77) then applies `dedekind_norm_condition_holds` to obtain `Computable₂` for the transformed constant.

Finally, the [number-field wrapper](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjectureProvedA.lean#L9-L42) identifies the public tower, local invariants, and constant with their internal definitions. These equalities let `SzpiroConjectureProofA.statement_proved_2` combine the discriminant estimate and computability proof without changing either conclusion.

### 4. Establish the rational local reduction estimates

For the rational argument, [integral rescaling and reduction-type estimates](../deobfuscated/Arithmetic/project-10/src/P/CurvePrimeBound_M64755.lean#L56-L68) supply two complementary facts: a change of variables putting the curve into the required reduction form, and bounds on the discriminant valuation for that reduction type, including the small-prime cases.

The integral-model criterion combines these facts in `curve_reduction_estimate`. From this estimate, [`sharp_szpiro_condition_holds`](../deobfuscated/Arithmetic/project-10/src/P/CurvePrimeBound_M64755.lean#L70-L74) extracts the conductor positivity and divisibility condition. That condition is the local input needed for the global bound.

### 5. Apply natural-number ABC at the shifted parameter

The [general rational bound](../deobfuscated/Arithmetic/project-10/src/P/OverRationals_M04824.lean#L9-L10) combines the conductor condition with `szpiro_prime_condition_holds`. To specialize it, [`OverRationals_1`](../deobfuscated/Arithmetic/project-10/src/P/OverRationals_M04824.lean#L15-L25) supplies `natural_inequality_at_reciprocal` at $n+5$ and checks $0<\varepsilon<1/5$ and $K\ge1$.

The resulting theorem proves three estimates at once: the invariant bound, a Faltings-height bound by $\log B$, and, for every integer $k\ge1$, a Tamagawa-product bound by $(2k)^{2^k}B^{12/k}$. The public theorem requires only the first.

### 6. Show that the rational conductor is exactly the one stated

The remaining issue is that the public and internal definitions use different types for Kodaira symbols. The proof of [`SzpiroConjectureProofB.ogg_values_eq`](../deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjectureProvedB.lean#L29-L56) translates witnesses in both directions across all eight Kodaira families, treating $\mathrm I_0^*$ separately from $\mathrm I_{r+1}^*$.

Because the translation preserves the admissible Ogg values themselves, their [infima and hence their conductor products agree](../deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjectureProvedB.lean#L58-L68). With this equality, the [final rational wrapper](../deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjectureProvedB.lean#L70-L78) rewrites the conductor, constant, size bound, and minimality predicate, then selects the invariant estimate.

## 4. Verification & Reproducibility

The two proved targets together cover all three conjuncts of [`SzpiroConjecture.Statement`](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean#L188-L191).

| Project | Proved target | Conclusion | Axiom receipt |
|---|---|---|---|
| `project-05` | [`Statements.SzpiroConjectureProvedA`](../deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjectureProvedA.lean#L40-L42) | `OverField ∧ ConstantComputable` | [Receipt A](../receipts/axioms/project-05__SzpiroConjectureProvedA.txt) |
| `project-10` | [`Statements.SzpiroConjectureProvedB`](../deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjectureProvedB.lean#L77-L78) | `OverRationals` | [Receipt B](../receipts/axioms/project-10__SzpiroConjectureProvedB.txt) |

Run each build from its corresponding project root:

```bash
# project-05
lake build Statements.SzpiroConjectureProvedA

# project-10
lake build Statements.SzpiroConjectureProvedB
```

Both axiom receipts report exactly `propext`, `Classical.choice`, and `Quot.sound` for the final theorems. Neither proof assumes ABC, Szpiro's conjecture, or any additional arithmetic axiom.
