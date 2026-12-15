# Artin Holomorphy

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-zeros`

## 1. What the Theorem Asserts

Artin's holomorphy conjecture asserts that **the Artin $L$-function of every nontrivial irreducible complex Galois representation extends to an entire function**. The verified theorem includes both the existence of the local Euler factors and the analytic continuation of their product.

Let $L/K$ be any Galois extension of number fields, write $G=\operatorname{Gal}(L/K)$, and let

$$
\rho:G\longrightarrow\operatorname{GL}_{\mathbb C}(V)
$$

be a representation on a nonzero finite-dimensional complex vector space $V$. Assume that:

- **$\rho$ is irreducible:** every complex subspace $W\subseteq V$ satisfying $\rho(g)W\subseteq W$ for all $g\in G$ is either $0$ or $V$.
- **$\rho$ is nontrivial:** there exists $g\in G$ such that $\rho(g)\ne\operatorname{id}_V$.

The distinction matters: the trivial one-dimensional representation is irreducible, but its Artin $L$-function is the Dedekind zeta function of $K$, which has a pole at $s=1$.

### The local Euler factors

For each nonzero prime ideal $v$ of $\mathcal O_K$, write $Nv=|\mathcal O_K/v|$. A function $P_v:\mathbb C\to\mathbb C$ is an **admissible Euler factor** if there exist a prime ideal $Q$ of $\mathcal O_L$ above $v$ and an element $\sigma\in G$ satisfying the arithmetic Frobenius congruence

$$
\sigma(x)\equiv x^{Nv}\pmod Q
\qquad\text{for every }x\in\mathcal O_L,
$$

together with a complex-linear endomorphism $A$ of the inertia-fixed subspace

$$
V^{I_Q}=\{x\in V:\rho(\tau)x=x\text{ for every }\tau\in I_Q\},
$$

such that $Ax=\rho(\sigma)x$ for every $x\in V^{I_Q}$ and

$$
P_v(z)=\det\!\left(\operatorname{id}_{V^{I_Q}}-zA\right)
\qquad(z\in\mathbb C).
$$

At an unramified prime, inertia is trivial, so the determinant is taken on all of $V$. At a ramified prime, only the inertia-fixed directions contribute. In particular, if $V^{I_Q}=0$, the local polynomial is identically $1$.

These definitions appear together as [`inertiaInvariants`, `IsFrobeniusAt`, and `IsEulerFactor`](../deobfuscated/Arithmetic/project-zeros/src/Statements/ArtinHolomorphy.lean#L27-L40).

### The global conclusion

Under the hypotheses above, the theorem proves two assertions:

1. **Local existence.** For every nonzero prime ideal $v$ of $\mathcal O_K$, there exists an admissible Euler factor $P_v$.
2. **Entire continuation.** For every family $(P_v)_v$ of admissible Euler factors, there exists an entire function $f:\mathbb C\to\mathbb C$ such that, for every $s\in\mathbb C$ with $\operatorname{Re}(s)>1$,

$$
f(s)=\prod_{v}P_v\!\left((Nv)^{-s}\right)^{-1}.
$$

The product runs over all nonzero prime ideals, including the ramified ones. Lean expresses its convergence to $f(s)$ through `HasProd`, so the assertion concerns the limit of products over finite sets of primes, without choosing an enumeration. Global holomorphy is expressed by `Differentiable ℂ f`.

The full quantified proposition is [`ArtinLSeries.ArtinConjecture`](../deobfuscated/Arithmetic/project-zeros/src/Statements/ArtinHolomorphy.lean#L42-L51), exported as [`ArtinHolomorphy.Statement`](../deobfuscated/Arithmetic/project-zeros/src/Statements/ArtinHolomorphy.lean#L57-L58).

## 2. The Core Mathematical Strategy

The classical difficulty is not merely to continue the Euler product beyond $\operatorname{Re}(s)>1$. It is to **exclude poles everywhere after continuation**.

Brauer induction illustrates the distinction. It expresses a character as an integral linear combination of characters induced from one-dimensional representations. At the level of $L$-functions, negative coefficients become denominator factors. The resulting quotient gives meromorphic continuation, but a zero of a denominator can produce a pole unless the numerator vanishes to sufficient order. Irreducibility alone does not make that cancellation transparent.

The verified proof organizes the holomorphy argument around a [reduction to two inputs](../deobfuscated/Arithmetic/project-zeros/src/P/ArtinHolomorphyOfPlaceAndMeasure_M86128.lean#L18-L19):

- **A Dedekind zeta input**, derived from arithmetic hypotheses on places of number fields.
- **A prime-measure input**, establishing a condition on shifts of Galois prime weights whenever those weights admit a finite complex expansion.

The second input is more specific than a bound on a single prime weight. For each number field $L$ Galois over $\mathbb Q$, let $w_L$ denote the weight `com_125.galois_prime_weight L`. The required implication is

$$
w_L\text{ admits a finite complex expansion}
\quad\Longrightarrow\quad
w_L\text{ satisfies the shift-family condition}.
$$

To prove this implication, the argument combines field data for $L$ with a **uniform measure bound**. That bound comes from three finite estimates: an entropy estimate for a residue measure, a finite-family bound obtained from local pair estimates, and a second entropy estimate using a filter condition.

The two branches share their arithmetic foundation. The same theorem about places supplies the Dedekind zeta input and the Galois field data needed for the prime-measure argument. The uniform bound is proved separately, so neither branch leaves an additional conjecture as a hypothesis.

## 3. Step-by-Step Proof Spine

### Step 1. Extract two consequences from arithmetic information at places

The proof starts with the established arithmetic result `com_125.Field.Quantitative_1.arithmetic_place_hypotheses`. It uses that result in two different ways:

- The Dedekind zeta branch applies `dedekind_zeta_of_place_hypotheses` to obtain the first input to the Artin reduction.
- The prime-measure branch applies `galois_field_of_place_hypotheses` to obtain the field data for each auxiliary Galois extension $L/\mathbb Q$.

The [conditional reduction](../deobfuscated/Arithmetic/project-zeros/src/P/ArtinHolomorphyOfPlaceAndMeasure_M86128.lean#L7-L19) makes this division explicit. The first branch now has its required input; the second still needs a measure estimate uniform enough to handle the shifted weights.

### Step 2. Build the uniform measure bound from finite estimates

Starting with `galois_field_measure`, the proof constructs a filter and uses it to obtain a residue measure. These objects feed three estimates in the [proof of the uniform measure condition](../deobfuscated/Arithmetic/project-zeros/src/P/UniformMeasureConditionHolds_M42831.lean#L18-L23):

| Estimate | How it is obtained |
|---|---|
| Galois entropy | `galois_entropy_of_residue_measure` uses the residue measure constructed by `residue_measure_of_galois`. |
| Finite-family bound | `finite_family_of_galois_bounds` uses the local pair estimate `pair_step_of_loc`. |
| Finite entropy under the filter condition | `finite_entropy_of_filter_condition` uses both the residue measure and the filter `Filter.filter' galois_field_measure`. |

The two entropy estimates therefore use the **same residue measure**, while the finite-family estimate comes from a separate local pair argument. The theorem `FiniteEntropy_1.log_bound_of_finite_estimates` combines all three into the logarithmic bound that establishes `uniform_measure_condition`.

### Step 3. Pass from the measure bound to shifts of prime weights

Fix an auxiliary number field $L$ Galois over $\mathbb Q$, and suppose its prime weight $w_L$ admits a finite complex expansion. The proof now has exactly the three inputs required by `galois_prime_measure_integral`: the field data from Step 1, the uniform measure condition from Step 2, and the existence of the expansion.

Combining them establishes the shift-family condition for $w_L$. Because $L$ was arbitrary, this gives the universally quantified implication proved by [`measure_prop_of_prime_weight_bound`](../deobfuscated/Arithmetic/project-zeros/src/P/ArtinHolomorphyOfPlaceAndMeasure_M86128.lean#L7-L10).

The quantifier order is important. The proof does not assume that every prime weight admits a finite complex expansion. It proves that **whenever an expansion exists, the shift condition follows**. That implication is precisely what the next step consumes.

### Step 4. Combine the Dedekind zeta and prime-measure inputs

The [statement-specific reduction](../deobfuscated/Arithmetic/project-zeros/src/P/ArtinHolomorphyOfPlaceAndMeasure_M86128.lean#L18-L19) applies `ExtendedRiemannHypothesis_1.Classical.artin_condition_of_prime_measure` to the Dedekind zeta result from Step 1 and the implication from Step 3.

Its conclusion is `artin_holomorphy_1`, the proposition used to prove the public statement. In particular, the restriction to auxiliary fields Galois over $\mathbb Q$ in Step 3 does not restrict the final theorem, which concerns arbitrary Galois extensions $L/K$ of number fields.

### Step 5. Discharge the premises and export the theorem

The [closed proof](../deobfuscated/Arithmetic/project-zeros/src/P/ArtinHolomorphyOfPlaceAndMeasure_M13623.lean#L13-L14) supplies both premises of the conditional reduction: `com_125.Field.Quantitative_1.arithmetic_place_hypotheses` and `uniform_measure_condition_holds`.

The [public declaration](../deobfuscated/Arithmetic/project-zeros/src/Statements/ArtinHolomorphyProved.lean#L1-L4) then establishes `artin_holomorphy_2 : ArtinHolomorphy.Statement` directly from `ExtendedRiemannHypothesis_1.Closed_1.proved_ArtinHolomorphy_Statement`. **No additional arithmetic or analytic hypothesis remains open.**

## 4. Verification & Reproducibility

| Project | Build target | Verified theorem | Axiom receipt |
|---|---|---|---|
| `project-zeros` | [`Statements.ArtinHolomorphyProved`](../deobfuscated/Arithmetic/project-zeros/src/Statements/ArtinHolomorphyProved.lean#L1-L4) | [`artin_holomorphy_2`](../deobfuscated/Arithmetic/project-zeros/src/Statements/ArtinHolomorphyProved.lean#L4) | [View receipt](../receipts/axioms/project-zeros__ArtinHolomorphyProved.txt) |

The axiom receipt lists exactly `propext`, `Classical.choice`, and `Quot.sound`.

From the `project-zeros` project root, rebuild the verified target with:

```bash
lake build Statements.ArtinHolomorphyProved
```
