# Effective Roth

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-11`

## 1. What the Theorem Asserts

Roth's theorem says that a real algebraic irrational admits only finitely many rational approximations of exponent $2+\varepsilon$ for any fixed $\varepsilon>0$. The **effective** statement gives an explicit denominator beyond which no such approximation can occur.

Let $n\in\mathbb N$, including $n=0$, and let $f\in\mathbb Z[X]$ have degree $d\ge 2$. Suppose that $f$ is irreducible over $\mathbb Q$, and let $\alpha\in\mathbb R$ be any root of $f$. Measure the size of $f$ by the sum of the absolute values of its coefficients:

$$
H(f)=\sum_{i\in\operatorname{supp}(f)}|f_i|,
\qquad f_i=[X^i]f.
$$

Define the explicit threshold

$$
T(d,n)=2^{\,2^{64}(n+1)^6
\left(\lfloor\log_2(d(n+1))\rfloor+2\right)^5}.
$$

Then **for every** $x,y\in\mathbb Z$ with $y>0$, the denominator condition

$$
\log y\ge T(d,n)\bigl(1+\log H(f)\bigr)
$$

implies the strict lower bound

$$
\boxed{\displaystyle
\left|\alpha-\frac{x}{y}\right|>y^{-2-\frac1{n+1}}.}
$$

No coprimality condition on $x$ and $y$ is required. The logarithms in the denominator condition are natural logarithms; only the integer logarithm inside $T(d,n)$ uses base two.

The distinction between a threshold for $\log y$ and one for $y$ matters. For example, take $f=X^3-2$, $\alpha=\sqrt[3]{2}$, and $n=1$. Then $H(f)=3$ and $\lfloor\log_2 6\rfloor=2$, so $T(3,1)=2^{2^{80}}$. The theorem gives

$$
\log y\ge 2^{2^{80}}(1+\log 3)
\quad\Longrightarrow\quad
\left|\sqrt[3]{2}-\frac{x}{y}\right|>y^{-5/2}.
$$

The cutoff is enormous, but every quantity in it is specified. Moreover, the discrete family of exponents covers every $\varepsilon>0$: choose $n$ with $1/(n+1)\le\varepsilon$, and the resulting lower bound is at least as strong as $y^{-2-\varepsilon}$.

The [formal statement](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveRoth.lean#L12-L25) defines the threshold as `rothExplicitThreshold` and packages the quantified assertion as `EffectiveRoth.Statement`.

## 2. The Core Mathematical Strategy

The classical obstacle is the gap between **bounding the number of exceptions and bounding the last exceptional denominator**. Even a numerical upper bound on the number of exceptionally good approximations would allow a single exception at an arbitrarily large denominator. An effective theorem must instead rule out an individual approximation once its denominator crosses a specified threshold.

The proof meets that requirement through a sufficient condition on a function of two natural numbers: the polynomial degree and the approximation index. The [explicit exponent theorem](../deobfuscated/Arithmetic/project-11/src/P/SetLintegralLeMulOfSubset_M00090.lean#L98-L99) proves this condition, called `binary_bound_condition`, for precisely the function $T$ above.

The quantitative heart of the argument is the interaction between two bounds. The first controls a **dimension** determined by the degree of an auxiliary polynomial. The second controls a **prime-residue expression** whose size depends on that dimension. The catch is that the dimension enters the residue calculation through an eighth power, followed by further powers whose exponents themselves grow with an auxiliary parameter.

To see why this remains manageable, write $P$ and $N$ for the auxiliary scales and $k$ for the dimension bound. The proof arranges the estimates so that

$$
k\le 2^{45PN}
\quad\Longrightarrow\quad
2(1000k^8)+2\le 2^{361PN}
\quad\Longrightarrow\quad
\text{prime-residue bound}\le 2^{2^{51}P^2N^3}.
$$

The first implication illustrates the key economy: raising $k$ to the eighth power multiplies its exponent by eight, and the remaining constants fit within the increase from $360PN$ to $361PN$. The subsequent residue and prime-power estimates work on the same scale.

The final calculation absorbs these bounds and the remaining degree factors into $T(d,n)$. Because the coefficient factor $1+\log H(f)$ is nonnegative, enlarging the numerical cutoff preserves the sufficient denominator condition. The resulting theorem requires no unproved auxiliary estimate or additional conjectural hypothesis.

## 3. Step-by-Step Proof Spine

### 1. Reduce the approximation theorem to a numerical condition

The [internal theorem](../deobfuscated/Arithmetic/project-11/src/P/Statement_M45653.lean#L6-L15) defines `rothExplicitThreshold_1` and states the desired approximation inequality as `ExplicitBounds_1.PolynomialGrowthBounds.Statement_6`.

Its proof applies `binary_bound_explicit_exponent` directly to the degree, irreducibility, root, positivity, and denominator hypotheses. Thus the numerical condition proved by that theorem is already strong enough to deliver the strict approximation inequality. What remains to understand is how the proposed threshold satisfies it.

### 2. Convert products, powers, and sums into exponent estimates

The [elementary dyadic lemmas](../deobfuscated/Arithmetic/project-11/src/P/SetLintegralLeMulOfSubset_M00090.lean#L7-L23) supply the arithmetic used throughout the calculation. For natural numbers $u,v,a,b,r$ with $u\le 2^a$ and $v\le 2^b$, they give

$$
uv\le 2^{a+b},
\qquad
u^r\le 2^{ar},
\qquad
u+v\le 2^{a+1}\quad\text{if }b\le a.
$$

The last inequality follows because both summands are at most $2^a$. In particular, replacing $u$ by $u+1$ costs at most one additional unit in the exponent. These rules allow the proof to compare nested expressions without expanding the integers they represent.

### 3. Bound the dimension needed by the residue estimate

Write $t$ for the approximation index called $n$ in Section 1, and $N$ for the separate auxiliary natural number called `n` in the dimension and residue estimates. Suppose that

$$
P\ge 3,\qquad 26\le N\le 2^{5P},
\qquad d\le 2^P,\qquad d(t+1)\le 2^P.
$$

Let $D(t)$ denote the auxiliary degree bound `unary_polynomial_degree_bound t`. The [dimension estimate](../deobfuscated/Arithmetic/project-11/src/P/SetLintegralLeMulOfSubset_M00090.lean#L75-L76), `dimension_bound_le_exp`, gives

$$
k:=\operatorname{dimension\_bound}\bigl(N,d,D(t)\bigr)
\le 2^{45PN}.
$$

This particular exponent matters because the next estimate accepts exactly $k\le 2^{45PN}$. Once the dimension is bounded, the residue calculation no longer needs the separate hypotheses on $d$ and $t$.

### 4. Control residue levels and prime powers

Under $P\ge 3$ and $26\le N\le 2^{5P}$, the [prime-residue estimate](../deobfuscated/Arithmetic/project-11/src/P/SetLintegralLeMulOfSubset_M00090.lean#L25-L44), `prime_residue_bound_le_exp`, takes the bound on $k$ from Step 3. Its first substantial calculation sets $X=2(1000k^8)+2$ and establishes

$$
X\le 2^{361PN},
\qquad
X^{4620N+40}\le 2^{1668542PN^2}.
$$

Here $N\ge 26$ ensures $4620N+40\le 4622N$, and $361\cdot4622=1668542$. This is where the additional factor of $N$ enters the exponent.

The proof also bounds the residue level $E$, defined by `residue_level_bound 2 (1000 * k ^ 8)`, and the associated prime-power expression:

$$
E\le 2^{7220PN},
\qquad
\operatorname{prime\_power\_bound\_1}(210,N,E)
\le 2^{2130000P^2N^2}.
$$

The full theorem bounds `prime_residue_bound_of_binary_bound log_count_bound 3 2 N k` by $2^{2^{51}P^2N^3}$. This replaces the nested residue calculation by a single power of two for the final comparison.

### 5. Assemble the cutoff and recover the public theorem

The [closing exponent calculation](../deobfuscated/Arithmetic/project-11/src/P/SetLintegralLeMulOfSubset_M00090.lean#L129-L139) bounds both $d+4$ and $d+2$ by $2^{P+1}$. It then applies the arithmetic of Step 2 to the remaining products, squares, and sums, bringing the total exponent below or equal to

$$
2^{64}(t+1)^6
\left(\lfloor\log_2(d(t+1))\rfloor+2\right)^5.
$$

To transfer this comparison to the denominator condition, the [coefficient calculation](../deobfuscated/Arithmetic/project-11/src/P/SetLintegralLeMulOfSubset_M00090.lean#L140-L142) identifies `coefficientNorm_1 f` with the real cast of the integer sum of absolute coefficients. Since $f$ is nonzero, that sum is at least one, so $\log H(f)\ge 0$. Multiplication by $1+\log H(f)$ therefore preserves the comparison.

Finally, the [public wrapper](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveRothProved.lean#L4-L13) checks by reflexivity that the two threshold definitions agree and that `EffectiveRoth.Statement` is exactly the type of the internal theorem. The public proof, `EffectiveRothProof.statement_proved_2`, is consequently the internal theorem itself, with no change of constants or hypotheses.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-11` | [`Statements.EffectiveRothProved`](../deobfuscated/Arithmetic/project-11/src/Statements/EffectiveRothProved.lean#L1-L13) | [Kernel axiom report](../receipts/axioms/project-11__EffectiveRothProved.txt) |

The receipt records the complete axiom dependencies of all three declarations:

| Declaration | Axioms |
|---|---|
| `EffectiveRothProof.definitions_eq_2` | `propext` |
| `EffectiveRothProof.sta_101` | `propext`, `Classical.choice`, `Quot.sound` |
| `EffectiveRothProof.statement_proved_2` | `propext`, `Classical.choice`, `Quot.sound` |

From the `project-11` directory, rebuild the proved target with:

```bash
lake build Statements.EffectiveRothProved
```
