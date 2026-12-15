# Effective Ridout

> **Verification status:** Lean `v4.34.1` · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-03`

## 1. What the Theorem Asserts

Roth's theorem limits how closely rational numbers can approximate a real algebraic irrational. Ridout's strengthening takes account of the prime factors of the numerator and denominator as well. The classical finiteness conclusion leaves a quantitative question unanswered: **how large can the denominator of an exceptional approximation be?** Effective Ridout gives an explicit threshold beyond which no exception is possible.

Fix arbitrary $d,t\in\mathbb N$ with $d\ge 2$, and put

$$
\varepsilon=\frac{1}{t+1},\qquad
Z=(d+t+2)^{(2d+4)^{24(t+1)^2+2}},\qquad
C(d,t)=2^{(Z+2)^{16000}}.
$$

Let $f=\sum_i a_iX^i\in\mathbb Z[X]$ have degree exactly $d$ and be irreducible over $\mathbb Q$. Let $\alpha\in\mathbb R$ be any root of $f$, and let $S$ be any finite set of primes. Define

$$
\|f\|_1=\sum_{i\in\operatorname{supp}(f)}|a_i|,
\qquad
L(S)=\sum_{\ell\in S}\log\ell,
$$

using natural logarithms. These are the quantities [`coefficientNorm`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveRidout.lean#L16) and [`logSum`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveRidout.lean#L28).

**For every pair of coprime integers $x,y$ with $x\ne 0$ and $y>0$**, the denominator condition

$$
\log y\ge C(d,t)\bigl(1+\log\|f\|_1+L(S)\bigr)
$$

implies the strict inequality

$$
\boxed{
\left|\alpha-\frac{x}{y}\right|
\prod_{\ell\in S}|x|_\ell\,|y|_\ell
>y^{-2-\varepsilon}.
}
$$

Here $|n|_\ell=\ell^{-v_\ell(n)}$ for a nonzero integer $n$. Thus the product is the reciprocal of the largest positive divisor of $|xy|$ supported on $S$. The more of $|xy|$ these primes account for, the stronger the required lower bound on the real approximation error.

Two special cases illustrate the difference:

- **No selected primes.** If $S=\varnothing$, the product is $1$, giving the effective Roth inequality $|\alpha-x/y|>y^{-2-\varepsilon}$.
- **Prime-power denominators.** If $S=\{p\}$ and $y=p^k$, coprimality gives $|x|_p=1$ for $k\ge 1$. The product is then $1/y$, so the conclusion strengthens to $|\alpha-x/y|>y^{-1-\varepsilon}$.

Both conclusions hold under the corresponding denominator condition. The formal statement separates the [quantified inequality and choice of $\varepsilon$](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveRidout.lean#L30-L36) from the [explicit constant and final proposition](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveRidout.lean#L44-L51).

## 2. The Core Mathematical Strategy

The obstacle to effectivity is that ruling out an infinite sequence of exceptionally good approximations does not bound the last exception. To obtain a denominator threshold, the proof needs estimates whose dependence on the input data survives every stage of the argument.

The formal proof separates that task into two parts: **derive a uniform threshold from polynomial estimates, then bound that threshold by an explicit function of $d$ and $t$.**

The first part brings together two kinds of information. On the prime side, a weighted simplex volume bound and a finite-measure estimate yield a prime estimate, which in turn supplies a polynomial condition. On the algebraic side, multivariate polynomial reduction, specialization, absolute-value estimates and a rank estimate enter the same [polynomial bound](../deobfuscated/Arithmetic/project-03/src/P/PolynomialComputability_M86714.lean#L13-L16).

That bound is combined with estimates for the size of a binary form arising from an approximation, polynomial heights and logarithms, a cubic form condition and a polynomial system condition. Given an admissible growth function $B:\mathbb N\to\mathbb N$, the resulting [iterated degree estimate](../deobfuscated/Arithmetic/project-03/src/P/PolynomialComputability_M86714.lean#L22-L26) yields the full Ridout inequality with a derived uniform constant $U_B(d,t)$.

The catch is that $U_B$ still contains auxiliary degree bounds, elimination bounds and a rapidly growing rank bound. The proof chooses a specific recursive complexity function whose required growth property is already proved. It then isolates the rank bound, absorbs it into a polynomial in $Z$, and controls the remaining arithmetic by a single exponential in $Z+2$.

Writing $U$ for the resulting derived constant and $H=1+\log\|f\|_1+L(S)$, the final implication is simply

$$
U(d,t)H\le C(d,t)H\le\log y.
$$

The first inequality holds because $H\ge 0$. The second is the hypothesis of the theorem. Thus the explicit threshold suffices for the already proved Ridout inequality, with **no outstanding growth, computability or approximation hypothesis**.

## 3. Step-by-Step Proof Spine

### Step 1. Assemble the polynomial estimate

The starting point is [`polynomial_computability_1`](../deobfuscated/Arithmetic/project-03/src/P/PolynomialComputability_M86714.lean#L13-L16). Its prime estimate comes from `prime_estimate_of_volume_bounds`, applied to `weighted_simplex_volume_bound` and `finite_measure_condition_34`.

The resulting prime condition joins the polynomial reduction, specialization and rank estimates in `polynomial_estimate_of_prime_ideal`. The output is precisely the polynomial bound condition required by the next step.

### Step 2. Turn degree growth into a denominator threshold

For any $B:\mathbb N\to\mathbb N$ satisfying `polynomial_bound_condition B`, the theorem [`ridout_bounds_of_polynomial_bound`](../deobfuscated/Arithmetic/project-03/src/P/PolynomialComputability_M86714.lean#L22-L26) produces five conclusions. Its fourth is the desired Ridout inequality with the constant obtained by applying `derived_uniform_bound` to `iterated_degree_bound_of_growth_function B`.

The [final internal theorem](../deobfuscated/Arithmetic/project-03/src/P/Statement_M59793.lean#L81-L82) supplies `ArithmeticGrowth.recursive_complexity_bound_spec` and selects that fourth conclusion with `.2.2.2.1`. This fixes $U(d,t)$ and proves the approximation inequality for it. What remains is a numerical comparison.

### Step 3. Control the degree and the exponent in the rank bound

Write $D$ for the intermediate degree given by `polynomial_degree_bound_three_params` in [`ridout_degree_poly`](../deobfuscated/Arithmetic/project-03/src/P/Statement_M59793.lean#L22-L37), and $g$ for `degree_growth_bound_3 (d + 2) t`. The first estimate is

$$
D+1\le(d+t+2)^{30}.
$$

The rank bound raises $D+1$ to the power $2^{2(g-1)}$. To control that exponent, put $L=\lfloor\log_2(d+2)\rfloor$. The proof of [`ridout_exponent_le`](../deobfuscated/Arithmetic/project-03/src/P/Statement_M59793.lean#L39-L49) uses the exact identity

$$
2(g-1)=24(L+1)(t+1)^2+2.
$$

Because $2^{L+1}\le 2d+4$, it follows that

$$
2^{2(g-1)}
=4\bigl(2^{L+1}\bigr)^{24(t+1)^2}
\le (2d+4)^{24(t+1)^2+2}.
$$

Combining the degree and exponent estimates gives the [rank bound](../deobfuscated/Arithmetic/project-03/src/P/Statement_M59793.lean#L51-L56)

$$
(D+1)^{2^{2(g-1)}}\le Z^{30}\le(Z+2)^{30}.
$$

This is where the nested power defining $Z$ enters: it absorbs the variable exponent in the rank estimate while leaving a fixed outer power of $30$.

### Step 4. Bound the remaining arithmetic

The proof tracks the size of each remaining expression using [two classes of bounds](../deobfuscated/Arithmetic/project-03/src/P/FgAdjoinAndIsTranscendenceBasis_M49544.lean#L6-L33):

| Lean predicate | Mathematical meaning |
|---|---|
| `Poly z e a` | $a\le(z+2)^e$ |
| `entire_function_condition z e a` | $a\le 2^{(z+2)^e}$ |

The key distinction is how powers behave. If $a\le 2^{(z+2)^e}$ and $b\le(z+2)^{e'}$, then

$$
a^b\le 2^{(z+2)^e b}\le 2^{(z+2)^{e+e'}}.
$$

Thus a polynomially bounded exponent costs only an addition of indices in the exponential bound. Products of two exponentially bounded quantities cost at most $\max(e,e')+1$.

With $z=Z$, the parameters $d,t,L$ have polynomial index $1$, and the rank has index $30$. The proof of [`ridout_bound_le_explicit`](../deobfuscated/Arithmetic/project-03/src/P/Statement_M59793.lean#L58-L79) unfolds the auxiliary, elimination and recursive degree bounds, applies the closure rules, and checks the resulting index against $16000$. This proves $U(d,t)\le 2^{(Z+2)^{16000}}$.

### Step 5. Transfer the inequality to the public statement

Because a nonzero integral coefficient has absolute value at least $1$, the polynomial contributes a nonnegative logarithm. The prime sum is nonnegative as well. Hence [`ridout_mono`](../deobfuscated/Arithmetic/project-03/src/P/Statement_M59793.lean#L8-L20) transfers the inequality from $U$ to the larger constant $C$, completing [`w_arith.Roth_1.Statement_1`](../deobfuscated/Arithmetic/project-03/src/P/Statement_M59793.lean#L81-L82).

Finally, the [five public definitions agree by reflexivity](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveRidoutProved.lean#L4-L10) with their internal counterparts. The [public proposition is definitionally identical to the internal theorem type](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveRidoutProved.lean#L12-L17), so the proof applies without any change of normalization, constant or quantifier.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-03` | [`Statements.EffectiveRidoutProved`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveRidoutProved.lean#L1-L17) | [Verified dependencies](../receipts/axioms/project-03__EffectiveRidoutProved.txt) |

The receipt confirms that `EffectiveRidoutProof.definitions_eq_2`, `EffectiveRidoutProof.sta_101` and `EffectiveRidoutProof.statement_proved_2` depend only on `propext`, `Classical.choice` and `Quot.sound`.

From the `project-03` project root, rebuild the verified target with:

```bash
lake build Statements.EffectiveRidoutProved
```
