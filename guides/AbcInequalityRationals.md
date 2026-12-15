# The $abc$ Inequality over the Rationals

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project `project-11`

## 1. What the Theorem Asserts

Let $a$ and $b$ be coprime positive integers, and put $c=a+b$. The three integers are then pairwise coprime. The $abc$ problem asks how large $c$ can be relative to the product of the distinct primes dividing $abc$.

That product is the **radical** of $abc$. For any positive integer $m$, define

$$
\operatorname{rad}(m)=\prod_{\substack{p\mid m\\p\text{ prime}}}p.
$$

**Theorem.** For every $n\in\mathbb N$, including $n=0$, and every $a,b,c\in\mathbb N$ satisfying

$$
a>0,\qquad b>0,\qquad \gcd(a,b)=1,\qquad a+b=c,
$$

one has the real inequality

$$
\boxed{
c\leq 2^{2^{2^{12n+90}}}
\operatorname{rad}(abc)^{\,1+\frac{1}{n+1}}.
}
$$

The multiplicative constant depends only on $n$, not on the triple. Its precise form comes from the height-three binary tower defined recursively by

$$
T_0(x)=x,\qquad T_{h+1}(x)=2^{T_h(x)}.
$$

Thus the theorem trades a smaller exponent for a larger explicit constant: $n=0$ gives exponent $2$ and constant $T_3(90)$, whereas $n=9$ gives exponent $11/10$ and constant $T_3(198)$.

**Relation to the usual $abc$ conjecture.** Given any real $\varepsilon>0$, choose $n$ with $1/(n+1)\leq\varepsilon$. Because $\operatorname{rad}(abc)\geq1$, the displayed theorem immediately gives

$$
c\leq K_\varepsilon\,\operatorname{rad}(abc)^{1+\varepsilon},
\qquad K_\varepsilon=T_3(12n+90).
$$

The formal statement therefore supplies more than the existence of a constant for each exponent margin: it specifies one explicitly.

The public definitions separate the three ingredients:

- [Radical and parametric inequality](../deobfuscated/Arithmetic/project-11/src/Statements/AbcInequalityRationals.lean#L15-L18): `naturalRadical` multiplies the distinct prime factors, and `NaturalInequalityAt` formulates the inequality for real parameters $\varepsilon$ and $K$.
- [Tower](../deobfuscated/Arithmetic/project-11/src/Statements/AbcInequalityRationals.lean#L28-L30): `tower` defines $T_h(x)$ by recursion on the height.
- [Universal bound](../deobfuscated/Arithmetic/project-11/src/Statements/AbcInequalityRationals.lean#L40): `AbcInequality` specializes those parameters to $1/(n+1)$ and $T_3(12n+90)$ for every natural number $n$.

The [exported proposition](../deobfuscated/Arithmetic/project-11/src/Statements/AbcInequalityRationals.lean#L46-L47) is `AbcInequalityRationals.Statement`.

## 2. The Core Mathematical Strategy

The difficulty is that the radical **retains prime support but forgets multiplicity**. For example,

$$
3+5^3=2^7,\qquad
\operatorname{rad}(3\cdot5^3\cdot2^7)=2\cdot3\cdot5=30,
$$

even though $c=128$. Coprimality separates the prime factors of the three terms, but it places no direct upper bound on their individual valuations.

In logarithmic terms, the distinction is particularly sharp:

$$
\log(abc)=\sum_{p\mid abc}v_p(abc)\log p,
\qquad
\log\operatorname{rad}(abc)=\sum_{p\mid abc}\log p.
$$

The theorem must control $\log c$ using the **unweighted** sum on the right, with a coefficient arbitrarily close to $1$ and an additive error independent of the triple.

The proof organizes that task around three successive estimates.

1. **From prime powers and residues to uniform counting.** A measure estimate obtained from prime-cell decomposition and scaling supplies the prime-power input. A separate residue estimate supplies a finite logarithmic-sum bound. Together with bounded-period expansion and weighted-order estimates, these yield a uniform cardinality bound under the differential hypotheses.
2. **From counting to polynomial bounds at places.** The proof converts a uniform counting bound $B$ into a polynomial bound at every level $j\geq2$, with error prescribed by `height_error_term B j`. The conversion uses polynomial elimination, including a weighted polynomial condition in prime characteristic from the Witt-lift theory, together with degree, vanishing, and extension estimates.
3. **From polynomial bounds to the explicit tower.** A logarithmic-exponential estimate complements the place-polynomial bounds. The tower reduction then produces the natural-number inequality, while a second logarithmic reduction gives a companion rational $abc$ condition.

The distinction between the last two steps matters: the counting theorem supplies the input to a height estimate, not the final exponent or tower constant by itself. The [central implication](../deobfuscated/Arithmetic/project-11/src/P/UniformDifferentialCardinalityBound_M95433.lean#L21-L27) makes those additional inputs explicit, and the [final assembly](../deobfuscated/Arithmetic/project-11/src/P/UniformCardinalityBoundForPrimeResidue_M51623.lean#L25-L30) supplies proofs of all of them.

**No auxiliary estimate remains an open hypothesis.**

## 3. Step-by-Step Proof Spine

### Step 1. Establish the prime-power measure bound

The [prime-power theorem](../deobfuscated/Arithmetic/project-11/src/P/PrimePowerBound_M02305.lean#L26-L31), `w_arith.PrimeSumEstimates.prime_power_bound`, proves `prime_power_bound_condition prime_power_bound_1` without additional premises.

Its proof applies `measure_bound_of_prime_decomposition`. The inputs include prime-cell decomposition, an analytic shift estimate, measure scaling, box-measure bounds, and polynomial measure estimates. Homogeneous counting, a prime-sum measure criterion, and the prime-indexed submodule theorem supply further ingredients for the reduction from measure conditions to the prime-power bound.

This gives the first of the two prime-dependent estimates needed for uniform counting.

### Step 2. Combine the prime-power and residue estimates

The [uniform counting theorem](../deobfuscated/Arithmetic/project-11/src/P/UniformDifferentialCardinalityBound_M95433.lean#L14-L19), `w_arith.PrimeSumEstimates.uniform_differential_cardinality_bound`, takes the prime-power estimate from Step 1 and a separate prime-residue condition.

The residue input enters through a specific logarithmic argument. First, `finite_log_sum_condition_holds` converts it into a finite logarithmic-sum condition. Then `uniform_residue_bound_of_log_sum` combines that condition with `exists_power_bounded_log_majorant` to obtain the required uniform residue estimate.

The proof feeds this estimate into `uniform_cardinality_estimate` alongside bounded-period expansion, finite logarithmic bounds, a logarithmic-sum estimate for finite polynomial data, and `weighted_order_bound_holds`.

The resulting cardinality bound applies to `DifferentialHypotheses`, with the explicit bound function

$$
B=\mathtt{prime\_residue\_bound\_of\_binary\_bound}
\;(\mathtt{log\_count\_bound}).
$$

The [unconditional counting result](../deobfuscated/Arithmetic/project-11/src/P/UniformCardinalityBoundForPrimeResidue_M51623.lean#L32-L33) supplies both premises, using `E.PrimeResidueEstimates.prime_residue_condition_holds_7` for the residue condition.

### Step 3. Turn the counting bound into a family of height estimates

The next step needs more than a bound on cardinality. It needs a polynomial estimate at each place, uniformly across the levels used in the tower argument.

The [conversion required by the central theorem](../deobfuscated/Arithmetic/project-11/src/P/UniformDifferentialCardinalityBound_M95433.lean#L21-L25) has the precise logical form

$$
\forall B,\quad
\text{uniform cardinality bound with }B
\;\Longrightarrow\;
\forall j\geq2,\quad
\text{place-polynomial bound with error }E(B,j),
$$

where $E(B,j)$ is `weighted_order_bound.height_error_term B j`.

The [proof of this conversion](../deobfuscated/Arithmetic/project-11/src/P/UniformCardinalityBoundForPrimeResidue_M51623.lean#L27-L29) applies `finite_logarithmic_condition_holds`. Its elimination argument uses `witt_lift_polynomial_condition.weighted_polynomial_condition_of_prime_char` and `MultivariatePolynomialCoefficients.elim`. Its extension argument combines coefficient bounds and multivariate polynomial reduction with degree and vanishing estimates, the latter resting on polynomial relations and gluing.

Applying this conversion to Step 2 gives the entire family of bounds needed for the final reduction.

### Step 4. Deduce the explicit inequality and its rational companion

The [joint implication](../deobfuscated/Arithmetic/project-11/src/P/UniformDifferentialCardinalityBound_M95433.lean#L21-L27), `w_arith.PrimeSumEstimates.abc_inequality_and_rational_abc_condition`, pairs that family with the estimate obtained from `log_exp_polynomial_bound` and `prime_residue_criterion`.

The two conclusions share these inputs but use different final reductions:

- `abc_natural_inequality_of_tower` gives the explicit natural-number inequality using `natural_inequality_of_tower_bound`.
- `log_bound_of_tower` gives the companion `rational_abc_condition_3` using `finite_log_condition_6`.

The [enclosing theorem](../deobfuscated/Arithmetic/project-11/src/P/UniformCardinalityBoundForPrimeResidue_M51623.lean#L25-L37), `w_arith.PrimeSumEstimates.finite_place_subring`, supplies the remaining inputs through `theta_table_size`, `log_bound_of_dedekind_conditions`, and `finite_log_condition_holds`. It proves both conclusions as a conjunction. The theorem `w_arith.abc_inequality` extracts the first component.

### Step 5. Identify the internal theorem with the public statement

The [public wrapper](../deobfuscated/Arithmetic/project-11/src/Statements/AbcInequalityRationalsProved.lean#L4-L17) checks by reflexivity that the radical, parametric inequality, tower, and universally quantified bound agree with their internal definitions.

It then verifies that the public statement is definitionally equal to the type of `w_arith.abc_inequality`. Consequently, `AbcInequalityRationalsProof.statement_proved_2` uses that theorem directly: no change of exponent, enlargement of the constant, or additional assumption intervenes.

## 4. Verification & Reproducibility

The conjecture has one verified public target.

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-11` | [`Statements.AbcInequalityRationalsProved`](../deobfuscated/Arithmetic/project-11/src/Statements/AbcInequalityRationalsProved.lean#L1-L17) | [Verified dependencies](../receipts/axioms/project-11__AbcInequalityRationalsProved.txt) |

The receipt records exactly `propext`, `Classical.choice`, and `Quot.sound` for each of the three public declarations:

- `AbcInequalityRationalsProof.definitions_eq_2`
- `AbcInequalityRationalsProof.sta_101`
- `AbcInequalityRationalsProof.statement_proved_2`

To rebuild the target from the `project-11` project root:

```bash
lake build Statements.AbcInequalityRationalsProved
```
