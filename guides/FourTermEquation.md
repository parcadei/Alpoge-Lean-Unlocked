# Four Term Equation

> **Verification status:** Lean `v4.34.1` (Mathlib `d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project `project-12`

## 1. What the Theorem Asserts

Consider a diagonal surface of degree $N$ in projective three-space. Some of its points arise simply by canceling the four terms in pairs. Away from these cancellation loci, the theorem gives an **explicit upper bound on projective height**, uniform in the exponent for every $N \ge 7$ except $N = 8$.

More precisely, let $F$ be any number field, with degree $d=[F:\mathbb Q]$, ring of integers $\mathcal O_F$, and discriminant $\Delta_F$. Let $N \in \mathbb N$ satisfy $N \ge 7$ and $N \ne 8$. For any coefficients $c=(c_0,c_1,c_2,c_3)\in(F^\times)^4$, suppose $x=(x_0,x_1,x_2,x_3)\in F^4$ satisfies

$$
c_0x_0^N+c_1x_1^N+c_2x_2^N+c_3x_3^N=0
$$

and the **off-lines condition**

$$
c_ix_i^N+c_jx_j^N\ne 0
\qquad (0\le i<j\le 3).
$$

The coordinates need not all be nonzero. The off-lines condition rules out two zero coordinates, but it permits one.

To measure the arithmetic complexity of the coefficients, define their **weighted prime count** by

$$
R_F(c)=
\sum_{\substack{\mathfrak p\subset\mathcal O_F\text{ nonzero prime}\\
\exists i:\,\operatorname{ord}_{\mathfrak p}(c_i)\ne 0}}
\log \mathrm N\mathfrak p,
\qquad
\mathrm N\mathfrak p=\#(\mathcal O_F/\mathfrak p).
$$

Each prime contributes once, regardless of how many coefficients it divides or how large their orders are. This includes primes in the denominators. Lean uses multiplicative valuations, so the condition $\operatorname{ord}_{\mathfrak p}(c_i)\ne 0$ appears as $v_{\mathfrak p}(c_i)\ne 1$ in the [definition of the bound](../deobfuscated/Arithmetic/project-12/src/Statements/FourTermEquation.lean#L22-L24).

Write $h$ for the logarithmic projective height `logHeight`, put $c^{-1}=(c_0^{-1},c_1^{-1},c_2^{-1},c_3^{-1})$, and let $A(m,n)$ denote Lean's Ackermann function `ack m n`. Then

$$
\boxed{
N\,h(x)\le
h(c^{-1})
+A(13,28)\,R_F(c)
+A(13,d+29)\bigl(1+\log|\Delta_F|\bigr).
}
$$

For example, over $\mathbb Q$ with nonzero integer coefficients, the prime count is $\log\operatorname{rad}(|c_0c_1c_2c_3|)$. If all four coefficients are $\pm1$, both coefficient terms vanish, leaving $N\,h(x)\le A(13,30)$.

The formal statement defines the weighted sum in [`count`](../deobfuscated/Arithmetic/project-12/src/Statements/FourTermEquation.lean#L14-L15) and the inequality in [`HeightLe`](../deobfuscated/Arithmetic/project-12/src/Statements/FourTermEquation.lean#L22-L24). The universal assertion [`OffLines`](../deobfuscated/Arithmetic/project-12/src/Statements/FourTermEquation.lean#L26-L27) fixes the auxiliary parameter at $29$. Both [`Bound` and `Statement`](../deobfuscated/Arithmetic/project-12/src/Statements/FourTermEquation.lean#L31-L35) unfold to that assertion.

## 2. The Core Mathematical Strategy

The first obstruction is geometric. For coefficients $(1,-1,1,-1)$, every point $[s:s:t:t]$ satisfies the equation. Taking $[s:t]=[m:1]$ gives points of height $\log m$ for arbitrarily large positive integers $m$, even though the coefficients and their prime count remain fixed. No bound of the stated form can hold on this line.

The off-lines condition removes precisely this type of degeneracy. Indeed, if one pair sums to zero, the complementary pair must also sum to zero. Over an algebraic closure, each cancellation fixes a ratio of coordinates up to a choice of $N$-th root, so the two cancellations together cut out a union of projective lines.

The remaining difficulty is arithmetic. Set $u_i=c_ix_i^N$. The equation now looks linear, $\sum_i u_i=0$, but it retains a strong local constraint: at every prime outside the coefficient support, each nonzero $u_i$ satisfies

$$
\operatorname{ord}_{\mathfrak p}(u_i)
=N\operatorname{ord}_{\mathfrak p}(x_i).
$$

Thus the primes counted by $R_F(c)$ are exactly those where a coefficient can shift the corresponding order away from the order of an $N$-th power. The height estimate must exploit the power structure without charging for every prime dividing the unknown coordinates.

The decisive arithmetic input is the [place-count estimate](../deobfuscated/Arithmetic/project-12/src/P/ValuationMonomialLtComparison_M71664.lean#L9) `CoprimeSumHypotheses.height_bound_of_place_count`. The proof supplies this estimate as `PolynomialEliminationData`, then applies a [Dedekind-domain height theorem](../deobfuscated/Arithmetic/project-12/src/P/ExistsBoundedIntegralVectors_M20912.lean#L35) to obtain the universal off-lines bound. Neither the estimate nor the elimination data remain as hypotheses of the final theorem.

The surrounding development also gives a concrete algebraic construction: a homogeneous degree-eight invariant factors after a suitable change of coordinates. That factorization proves a matrix-row condition used in companion height results. It is useful for understanding the geometry, but the final application proving `off_lines` does not take the matrix-row condition as a separate argument.

## 3. Step-by-Step Proof Spine

### 1. Put the arithmetic estimate into the required form

The [valuation module](../deobfuscated/Arithmetic/project-12/src/P/ValuationMonomialLtComparison_M71664.lean#L7-L9) supplies two distinct results. One is a height alternative, obtained from `CoprimeSumHypotheses.four_term_height_alternative`. The other is the elimination data needed for the off-lines theorem.

For the latter, `collapse_dual_numbers` applies `CoprimeSumHypotheses.height_bound_of_place_count` directly, forwarding the exponent, both restrictions $7\le N$ and $N\ne8$, the tuples $c,x$, and the remaining premise. Its conclusion has exactly the type `PolynomialEliminationData` required by the next step.

### 2. Deduce the uniform height bound

With the elimination data available, the [main assembly theorem](../deobfuscated/Arithmetic/project-12/src/P/ExistsBoundedIntegralVectors_M20912.lean#L35) is a single application:

```lean
theorem off_lines : OffLines_1 :=
  dedekind_height_condition_holds_1 collapse_dual_numbers
```

The important distinction is between the input and the conclusion. The input is an elimination result; the conclusion is already the full assertion over all number fields, admissible exponents, coefficients, and off-lines solutions. No further choice of constants or exceptional set is needed.

### 3. Identify the internal theorem with the public statement

The [proved wrapper](../deobfuscated/Arithmetic/project-12/src/Statements/FourTermEquationProvedA.lean#L10-L16) checks three definitional equalities by reflexivity:

- `absolute_log_height_eq_2` identifies the weighted prime counts `count` and `count_1`.
- `logarithmic_radical_eq_2` identifies the inequalities `HeightLe` and `HeightLe_1`.
- `all_fields_at_eq_2` identifies the quantified assertions `OffLines` and `OffLines_1`.

Consequently, the equality `sta_101` identifies `FourTermEquation.Bound` with `OffLines_1` without changing any normalization, constant, or quantifier. The final theorem `statement_proved_2` transports `off_lines` across this equality.

### 4. Companion geometry: why an eighth-power factor appears

The [algebraic identities](../deobfuscated/Arithmetic/project-12/src/P/AdditionFormulaDerivatives_M93974.lean#L12-L21) express the auxiliary invariant as

$$
Q(a,b,c,d)=\Theta\bigl((a-b)^2-4cd,\;ab,\;cd\bigr),
\qquad Q(\lambda u)=\lambda^8Q(u),
$$

where $\Theta$ denotes `theta_quartic_addition_formula`. Homogeneity allows the proof to check vanishing on normalized coordinates and then recover it after scaling.

The key [polynomial factorization](../deobfuscated/Arithmetic/project-12/src/P/AdditionFormulaDerivatives_M93974.lean#L32-L39), valid over any commutative ring, uses

$$
U(X)=2X^8-224X^6+2240X^4-3584X^2+512.
$$

With this notation,

$$
\begin{aligned}
&\Theta\bigl(4((X^4-16)^2-p),\,p,\,64X^4\bigr)\\
&\quad=256\bigl(p-(X-2)^8\bigr)\bigl(p-(X+2)^8\bigr)\\
&\qquad\quad{}\cdot\bigl(p^2-pU(X)+(X^2+4)^8\bigr).
\end{aligned}
$$

The quadratic factor also [splits when $i^2=-1$](../deobfuscated/Arithmetic/project-12/src/P/AdditionFormulaDerivatives_M93974.lean#L41-L43), with roots $(iX-2)^8$ and $(iX+2)^8$. For the matrix-row argument, however, the first linear factor already suffices.

Indeed, the [normalized tuple](../deobfuscated/Arithmetic/project-12/src/P/AdditionFormulaDerivatives_M93974.lean#L20-L21) is

$$
\bigl((x^2+3-2y)^2,\;(x^2+3+2y)^2,\;-2(x+1)^4,\;-32\bigr).
$$

Setting $X=x+1$, the [matrix-row proof](../deobfuscated/Arithmetic/project-12/src/P/AdditionFormulaDerivatives_M93974.lean#L149-L162) shows that the product of the first two entries is precisely $p=(X-2)^8$. It also matches the other two arguments of $\Theta$ to the factorization. The first linear factor therefore vanishes, forcing $Q=0$.

### 5. Companion arithmetic: combine the geometric and valuation results

The [companion assembly](../deobfuscated/Arithmetic/project-12/src/P/ExistsBoundedIntegralVectors_M20912.lean#L26-L33) combines the matrix-row theorem `ideal_factorization_condition_8` with `is_birational` to obtain a number-field height bound.

Separately, `quadratic_decomposition_property_holds` combines the height alternative from Step 1 with `number_field_valuation_condition_holds_12`. The resulting four-term condition and the geometric height bound then supply the two inputs for `four_term_solution_condition_holds` and `four_term_equation_condition_holds_1`.

These companion results explain where the octic geometry and valuation alternative meet. The direct proof of the public bound is complete in Steps 1–3.

## 4. Verification & Reproducibility

The single proved target establishes `FourTermEquation.Bound`, hence `FourTermEquation.Statement`, with **no open hypotheses**.

| Project | Proved target | Axiom audit |
|---|---|---|
| `project-12` | [`Statements.FourTermEquationProvedA`](../deobfuscated/Arithmetic/project-12/src/Statements/FourTermEquationProvedA.lean#L1-L18) | [Axiom receipt](../receipts/axioms/project-12__FourTermEquationProvedA.txt) |

The receipt confirms that all five declarations in `FourTermEquationProofA`, including `statement_proved_2`, depend only on `propext`, `Classical.choice`, and `Quot.sound`.

To rebuild the verified target from the `project-12` root, run:

```bash
lake build Statements.FourTermEquationProvedA
```
