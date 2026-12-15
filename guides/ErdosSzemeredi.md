# Erdős–Szemerédi

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-03`

## 1. What the Theorem Asserts

An arithmetic progression has remarkably few distinct sums; a geometric progression has remarkably few distinct products. The Erdős–Szemerédi sum–product principle says that a finite set cannot exhibit both kinds of structure at once. Over number fields of bounded degree, the verified theorem makes this principle quantitative, with explicit constants and an arbitrarily small loss in the growth exponent.

Throughout, let $d,n\in\mathbb N$, let $F$ be any number field with $[F:\mathbb Q]\le d$, and put

$$
\varepsilon=\frac{1}{n+1}.
$$

Both conclusions use the same [base-two tower function](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemeredi.lean#L27-L33), defined for $k,x\in\mathbb N$ by

$$
T_0(x)=x,\qquad T_{k+1}(x)=2^{T_k(x)}.
$$

### Three sets

Let $A,B,C\subseteq F$ be nonempty finite sets with $0\notin A$ and $0\notin C$. There is no restriction on whether $B$ contains zero. Write

$$
A+B=\{a+b:a\in A,\ b\in B\},\qquad
AC=\{ac:a\in A,\ c\in C\}.
$$

For every $N\in\mathbb N$ satisfying

$$
\max\{|A|,|B|,|C|\}\le N
\qquad\text{and}\qquad
N\ge T_9\bigl(10^9(n+1)^2+d\bigr),
$$

the [three-set theorem](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemeredi.lean#L43-L46), with its [explicit cutoff](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemeredi.lean#L52), gives the strict alternative

$$
\boxed{
|A+B|>|A||B|N^{-\varepsilon}
\qquad\text{or}\qquad
|AC|>|A||C|N^{-\varepsilon}.
}
$$

The normalization matters: the two lower bounds use the sizes of the respective Cartesian products, not $N^2$. In particular, the sets need not have comparable sizes.

Taking $A=B=C$ and $N=|A|$ recovers the familiar near-quadratic conclusion for a set avoiding zero and meeting the cutoff:

$$
\max\{|A+A|,|AA|\}>|A|^{2-\varepsilon}.
$$

### Many terms

Now let $h\in\mathbb N$ with $h\ge 2$, and let $A\subseteq F$ be any nonempty finite set. Define the [sets of $h$-fold sums and products](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemeredi.lean#L17-L21) by

$$
S_h(A)=\left\{\sum_{i=1}^h a_i:(a_1,\ldots,a_h)\in A^h\right\},
\qquad
P_h(A)=\left\{\prod_{i=1}^h a_i:(a_1,\ldots,a_h)\in A^h\right\}.
$$

Repetitions are allowed, and each distinct output is counted only once. The [many-term theorem and its explicit constant](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemeredi.lean#L48-L54) give

$$
\boxed{
|A|^{h-\varepsilon}
\le T_9\bigl(10^9h^4(n+1)^2+d+1\bigr)
\max\{|S_h(A)|,|P_h(A)|\}.
}
$$

Here zero is allowed and there is no minimum size requirement. The price is that the tower enters as a multiplicative constant rather than a cutoff. For fixed $h,d,n$, the exponent is within $\varepsilon$ of the elementary upper bound $h$ coming from the $|A|^h$ input tuples.

The public assertion [`ErdosSzemeredi.Statement`](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemeredi.lean#L60-L61) is precisely the conjunction `ThreeSets ∧ ManyTerms`.

## 2. The Core Mathematical Strategy

The obstacle is **simultaneous concentration**. Counting pairs gives $|A||B|$ representations of sums, but these representations may be distributed over very few values. For instance, the $N^2$ ordered pairs from $\{1,\ldots,N\}$ give just $2N-1$ distinct sums. The same count holds for products of pairs from $\{1,2,\ldots,2^{N-1}\}$ when the set consists of the $N$ successive powers of two.

More precisely, the average number of representations per attained sum is $|A||B|/|A+B|$, and the corresponding average for products is $|A||C|/|AC|$. The three-set theorem says that **at least one of these averages is strictly less than $N^\varepsilon$**. The difficulty is to rule out simultaneous concentration even when the two operations share only the set $A$.

The formalization obtains both growth conclusions from a [single arithmetic theorem](../deobfuscated/Arithmetic/project-03/src/P/IndependenceBoundsOfModelLiftingJump_M05309.lean#L18-L26). Two quantitative arguments in its proof explain how the arithmetic inputs acquire explicit scales.

**Controlling a logarithmic loss.** For $0<\varepsilon\le 1$, the proof chooses $\kappa=\varepsilon^2e^{-22/\varepsilon}/100$. The point of this choice is that even after paying a logarithmic factor, the resulting quantity remains exponentially small. The [explicit estimate](../deobfuscated/Arithmetic/project-03/src/P/GroupBoundExp_M10633.lean#L13-L44) is

$$
\kappa(1-\log\kappa)+\kappa\log 2
\le \frac{\varepsilon}{2}e^{-21/\varepsilon}.
$$

Indeed, expanding $\log\kappa$ bounds $1-\log\kappa+\log 2$ by $31/\varepsilon$. Multiplication by $\kappa$ then leaves only $(31/100)\varepsilon e^{-22/\varepsilon}$, which fits inside the required bound. A downward-monotonicity argument subsequently replaces the exponential parameter by a power of two.

**Separating arithmetic scales.** A second argument combines a height estimate with a restriction on valuations obtained from an arithmetic polynomial principle. It produces an explicit growth function $g\mapsto T_5(10^8(g+1)^3)$. An integral-model condition then allows the proof to use that same function for scale separation, without increasing the tower height at this step.

These estimates serve different purposes. The first supplies a numerical parameter for the number-field absolute-value argument; the second supplies a growth bound for the Dedekind-field argument. The joint theorem combines them with integral zero-set bounds, a hierarchy of scales, compatibility across families of primes, and a condition on valued intermediate fields. All these inputs are proved, leaving **no open hypotheses**.

## 3. Step-by-Step Proof Spine

1. **Obtain a parameter that survives the logarithmic loss.**  
   For every real $0<\varepsilon\le 1$, the [exponential parameter theorem](../deobfuscated/Arithmetic/project-03/src/P/GroupBoundExp_M10633.lean#L48-L49), `group_bound_exp`, establishes `real_parameter_pair_condition` at $\kappa=\varepsilon^2e^{-22/\varepsilon}/100$. The [monotonicity theorem](../deobfuscated/Arithmetic/project-03/src/P/GroupBoundExp_M10633.lean#L82-L83), `group_bound_mono_1`, shows that the condition remains valid when $\kappa$ decreases. It therefore suffices to find a convenient explicit lower bound for $\kappa$.

2. **Pass from the exponential parameter to a dyadic one.**  
   For $s\in\mathbb N$ and real $\varepsilon\le 1$ satisfying $1\le\varepsilon s$, the [dyadic comparison](../deobfuscated/Arithmetic/project-03/src/P/GroupBoundExp_M10633.lean#L86-L87), `dyadic_le_exp_bound`, gives

   $$
   2^{-50s}\le\frac{\varepsilon^2e^{-22/\varepsilon}}{100}.
   $$

   The [final comparison steps](../deobfuscated/Arithmetic/project-03/src/P/GroupBoundExp_M10633.lean#L118-L122) pass through $1/(100s^2\,2^{32s})$, separating the polynomial and exponential costs. Step 1 now yields the [required reduction condition](../deobfuscated/Arithmetic/project-03/src/P/GroupBoundExp_M10633.lean#L124-L131), `dedekind_reduction_condition_holds`. For the public exponent $\varepsilon=1/(n+1)$, one may take $s=n+1$ exactly.

3. **Build the height-five arithmetic growth bound.**  
   Independently, the [Dedekind growth theorem](../deobfuscated/Arithmetic/project-03/src/P/DedekindGrowthTowerFive_M11123.lean#L9-L10), `dedekind_growth_tower_five`, uses the height result `bombieri_lang_height_conjecture_holds_1` twice: first with `arithmetic_polynomial_principle.1` to obtain a valuation restriction, then with that restriction in `prime_valuation_condition_holds_3`. The resulting growth function is

   $$
   G(g)=T_5\bigl(10^8(g+1)^3\bigr).
   $$

   Despite its name, the height result is a proved input here, not a conjecture assumed by the sum–product theorem.

4. **Convert growth into scale separation.**  
   The [scale-separation theorem](../deobfuscated/Arithmetic/project-03/src/P/IndependenceBoundsOfModelLiftingJump_M05309.lean#L18), `valuation_comparison_of_transcendental`, applies `dedekind_prime_condition_holds` to the integral-model condition `dedekind_integral_model_condition_holds` and the growth result from Step 3. Its conclusion is `ScaleSeparationBounds` for precisely the same function $G$.

5. **Combine the arithmetic inputs to prove both growth statements.**  
   The [joint theorem](../deobfuscated/Arithmetic/project-03/src/P/IndependenceBoundsOfModelLiftingJump_M05309.lean#L20-L22), `independence_bounds_of_model_lifting_jump`, supplies four inputs to `arithmetic_growth_of_auxiliary_bounds`:
   - **Number-field absolute-value laws:** `number_field_absolute_value_laws_hold_1` combines Step 2 with `integral_zero_set_bounds`, `scale_hierarchy_holds`, `dedekind_field_estimate_holds_2`, and `dedekind_bound_condition_holds`.
   - **Prime-family compatibility:** `prime_family_compatibility_holds`.
   - **Valued intermediate fields:** `valued_intermediate_field_condition_holds_2`.
   - **Dedekind-field bounds:** `dedekind_field_condition_holds_15` combines Step 4 with `arithmetic_growth_condition_holds` and `effective_dedekind_condition_holds`.

   The conclusion is already the conjunction `ThreeSets_1 ∧ ManyTerms_1`. The [two projections](../deobfuscated/Arithmetic/project-03/src/P/IndependenceBoundsOfModelLiftingJump_M05309.lean#L24-L26), `three_sets` and `many_terms`, extract its components without any further loss in the constants.

6. **Identify the internal conclusions with the public statement.**  
   The [definition comparison](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemerediProved.lean#L4-L13), `ErdosSzemerediProof.definitions_eq_2`, checks seven equalities by reflexivity: the two tuple-image constructions, the tower recursion, the two general bound predicates, and their explicit specializations. The [statement comparison](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemerediProved.lean#L15-L18), `ErdosSzemerediProof.sta_101`, likewise identifies the public assertion with the conjunction of the two internal theorem types. The [final proof](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemerediProved.lean#L20-L21), `ErdosSzemerediProof.statement_proved_2`, transports the pair from Step 5 across that equality.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-03` | [`Statements.ErdosSzemerediProved`](../deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemerediProved.lean#L1-L21) | [Kernel axiom report](../receipts/axioms/project-03__ErdosSzemerediProved.txt) |

The receipt confirms that `ErdosSzemerediProof.definitions_eq_2`, `ErdosSzemerediProof.sta_101`, and `ErdosSzemerediProof.statement_proved_2` each depend only on `propext`, `Classical.choice`, and `Quot.sound`. Neither growth conclusion requires a conjectural axiom.

From the `project-03` directory, rebuild the verified target with:

```bash
lake build Statements.ErdosSzemerediProved
```
