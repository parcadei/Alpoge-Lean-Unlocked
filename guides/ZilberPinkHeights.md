# Zilber–Pink Heights

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-zilber-pink`

## 1. What the Theorem Asserts

The qualitative Zilber–Pink conjecture asks for finiteness of the optimal subvarieties of a given variety $V$.
The height theorem goes further: it bounds **how many optimal subvarieties occur, how large their defining equations must be, and how complicated their special closures can be**.
It also bounds the projective models in which these arithmetic measurements are made.

### Optimality and arithmetic size

A subvariety is a nonempty irreducible closed set. Its Krull dimension is the supremum of the lengths $m$ of strictly increasing chains $W_0\subsetneq\cdots\subsetneq W_m$ of subvarieties contained in it.
The **defect** of $W$ measures the dimension gap between $W$ and its smallest-dimensional special enclosure:

$$
\operatorname{def}(W)
=
\inf\{\dim S : S\text{ special},\ W\subseteq S\}-\dim W.
$$

A subvariety $W\subseteq V$ is **optimal in $V$** if every subvariety $W'$ with $W\subsetneq W'\subseteq V$ satisfies $\operatorname{def}(W)<\operatorname{def}(W')$.
Thus an enlargement that preserves defect already rules out optimality ([pure definitions](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L62-L83) · [general definitions](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L97-L110)).

The ambient geometry starts from an integral Lie lattice $L$ of rank $n$. In the pure case, writing $A_J=\operatorname{ad}(J)$ and $B$ for the Killing matrix, the period domain is the connected component through $J_0$ of

$$
\{J\in\mathbb R^n:A_J^3=-A_J,\quad -B(I+2A_J^2)\text{ is positive definite}\}.
$$

Special sets arise from rational Lie subalgebras and their arithmetic translates. The mixed construction incorporates graded pieces of weights $0,1,2$ and works in $\mathbb C^n$ ([pure geometry](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L15-L35) · [mixed geometry](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L131-L200)).

An integer polynomial has **size at most $b$** if its total degree and every absolute coefficient are at most $b$.
A set is cut out over integers at size $b$ if its equations on the projective cone have that size, allowing one auxiliary algebraic parameter $\eta$ annihilated by a nonzero integer polynomial of the same size.
This is an explicit equation bound, not merely a bound on logarithmic height ([pure equations](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L265-L268) · [mixed equations](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L352-L374)).

### The explicit bounds

For natural-number arguments, put $T_0(x)=x$ and $T_{k+1}(x)=2^{T_k(x)}$.
The theorem uses the following [iterated exponential](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L208-L210) and Ackermann bounds:

| Quantity | Exact bound |
|---|---|
| [Pure model size](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L250) | $A(s)=\operatorname{ack}(20,s+9)$ |
| [Pure degree and field dependence](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L252) | $C(\delta,e)=T_{n^2+99}(\delta+e+\kappa)$, where $\kappa=A(A(s))$ |
| [Mixed model size](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L383) | $H(s)=\operatorname{ack}(26,s+1)$ |

With this notation, [`ZilberPinkHeights.Statement`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L392-L393) is the conjunction of the following three assertions.

### I. Existence of bounded pure models

Take any $n,M,s\in\mathbb N$, integral Lie lattice $L$ of rank $n$, period point $J_0\in\mathbb R^n$, and subgroup $\Gamma\leq\mathrm{GL}_n(\mathbb Z)$ satisfying:

- $n\leq s$ and every structure constant of $L$ has absolute value at most $s$;
- $0<M\leq s$ and $3\mid M$;
- $\Gamma$ consists of integral automorphisms preserving the domain and has index at most $s$ in that automorphism group.

There exist $r\in\mathbb N$, a system $\theta$ of $r$ forms, and $\zeta\in\mathbb C$ giving a [projective model](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L278-L288) of size at most $A(s)$ for $\Gamma\cap\Gamma(M)$, where $\Gamma(M)$ imposes congruence to the identity modulo $M$.
The size bound controls the number and common positive weight of the forms, an annihilating polynomial for $\zeta$, and the equations and nonvanishing conditions defining the image cone.

The model satisfies two further conclusions, both measuring optimality for **the original group $\Gamma$** ([`ModelHeights`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L310-L312)).

**Field and degree bounds.** Every closed $V$ admits a presentation by equations of degree at most some $\delta\in\mathbb N$ over a finitely generated field $\mathbb Q\subseteq K\subseteq\mathbb C$ containing $\zeta$.
For every such presentation, every degree bound $D\in\mathbb N$ with $[K:\mathbb Q(t_1,\ldots,t_m)]\leq D$ for some algebraically independent tuple, and every positive integer $e$, put

$$
\omega=C(\delta,e)D^{1/e},
\qquad
\omega'=\bigl(C(\delta,1)D\bigr)^\kappa.
$$

Then the set of optimal $W\subseteq V$ is finite, with cardinality at most $\omega$. Moreover, for each such $W$:

- $W$ is an irreducible component of a set $Z$ cut out over $K$ in degree at most $\omega$;
- there is a **least** special set $S$ containing $W$, and its rational Lie subalgebra admits integral spanning vectors with every coordinate bounded in absolute value by $\omega'$.

The component qualification matters: the theorem does not require $W$ itself to be defined over $K$.
See [`FewOptimal`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L231-L248) and [`ModelBound`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L290-L294).

**Integer equation bounds.** For every closed $V$ cut out over integers at size $b\in\mathbb N$, the number of optimal subvarieties and the equation size of each are at most

$$
A^{\circ 12}(b+s).
$$

If $\dim W=0$, every coordinate ratio $x_i/x_j$ of every point $x$ on its cone satisfies a nonzero integer polynomial of that same bounded size ([`OptimalHeights`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L304-L308)).

### II. Bounds for an arbitrary pure model

Under the same hypotheses, suppose a projective model $(r,\theta,\zeta)$ of size at most $s$ is already given for $\Gamma\cap\Gamma(M)$.
Then there exists $\xi\in\mathbb C$ such that $(r,\theta,\xi)$ is a model of size at most $A(s)$ satisfying both preceding conclusions, now with $\xi\in K$ in the field bound.
The coordinate system $\theta$ is unchanged; only the algebraic parameter may change ([`AnyModelBounds`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L320-L323)).

### III. Mixed models and heights

Take any mixed datum $D$ of rank $n$, period point $\mu_0\in\mathbb C^n$, and $N,s\in\mathbb N$ with $0<N\leq s$.
Assume the same rank and structure-constant bounds as above, and require the grading vector and a spanning family for the distinguished rational subspace $D.u$ to have coordinate numerators and denominators bounded in absolute value by $s$ ([mixed size and index](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L333-L344)).

There exist a subgroup $\Lambda$ of integral automorphisms of index at most $H(s)$, with every element congruent to the identity modulo $N$, and a [model](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L358-L370) $\theta$ of size at most $H(s)$ satisfying:

- **Equations for rational Lie subalgebras.** For every $\omega\in\mathbb N$ and every rational Lie subalgebra $U\subseteq\mathbb Q^n$ spanned by vectors of coordinate height at most $\omega$, the $\Lambda$-saturation of its domain is cut out over integers at size $H(\omega+s)$.
- **Optimal subvarieties.** For every arithmetic overgroup $\Gamma\supseteq\Lambda$ and every $\Gamma$-closed $V$ cut out over integers at size $b$, the optimal subvarieties form a finite set of cardinality at most $H(b+s)$, and each is cut out over integers at size $H(b+s)$.

These are precisely the two conclusions of [`MixedShimuraBounds.Models.Heights`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean#L376-L388).

## 2. The Core Mathematical Strategy

The difficulty is that **defect sees dimensions, not coefficients**. Even knowing that only finitely many optimal subvarieties occur gives no uniform control over their fields of definition, their equations, or the arithmetic complexity of the special sets containing them.

The pure theorem separates two kinds of control. Over a finitely generated field, the exponent $1/e$ can be made arbitrarily small by increasing $e$, at the cost of increasing the tower constant $C(\delta,e)$. Over the integers, the theorem instead controls degrees and coefficients simultaneously, even for individual coordinate ratios at optimal points.

The proof obtains these conclusions through two complementary uses of finite-scale arithmetic:

- **Constructing a model:** a bounded-form height estimate combines with valuation estimates for partial derivatives at $p$-adic and complex places. A polynomial criterion for box parametrization converts these inputs into the unlikely-intersection height condition.
- **Keeping a prescribed model:** a finite-scale transfer supplies the data for a filtration-breakpoint argument. The same derivative estimates, now paired with a finite-scale estimate, yield the condition needed to retain the original coordinates.

The mixed argument takes a different route. It passes from valuation information on a fixed subfield to explicit unit-ratio bounds, then uses finite encoding to obtain theta-generation data. The resulting growth estimate supplies the mixed model and height assertion.

The three branches correspond to the three conjuncts of the theorem. In particular, the condition named `number_field_zeta_condition` is [proved equivalent to the mixed height statement](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeightsDefinitions.lean#L248-L257); it is not an additional analytic conjecture assumed by the result.

## 3. Step-by-Step Proof Spine

1. **Obtain the bounded-form estimate.**  
   Starting from `ArithmeticDifferentials.FiniteScaleHypotheses`, the [height module](../deobfuscated/Arithmetic/project-zilber-pink/src/P/UnlikelyIntersectionHeightOfDegreeAndZ_M50948.lean#L4-L5) applies `BasicConstructions_4.finite_bound_of_scale_hypotheses_1` to the analytic-polynomial result `PolynomialMethods.PolynomialSpan_4.AnalyticPolynomial_2.exi_114`. The output is `PolynomialMethods.bounded_form_zilber_pink_height_bound`, the precise height input required by the next criterion.

2. **Pass from bounded forms to optimal-subvariety bounds.**  
   The [polynomial criterion](../deobfuscated/Arithmetic/project-zilber-pink/src/P/UnlikelyIntersectionHeightOfDegreeAndZ_M50948.lean#L6) takes that estimate together with `PolynomialMethods.J.padic_complex_valuation_partial_deriv`. Its conclusion, `PolynomialMethods.unlikely_intersection_height_condition`, supplies the model witnesses and bounds from which the first pure assertion is extracted.

3. **Handle a model whose coordinates are already fixed.**  
   The [finite-index module](../deobfuscated/Arithmetic/project-zilber-pink/src/P/FiniteIndexConditionOfFiltrationBreakp_M43695.lean#L4-L5) applies `BasicConstructions_4.finite_scale_transfer_elim`. Inside that transfer, the filtration-breakpoint criterion combines the derivative valuations with `BasicConstructions_4.finite_scale_estimate`. The resulting `PolynomialMethods.finite_index_condition_23` supplies the new parameter $\xi$ and bounds without replacing $\theta$.

4. **Produce the mixed height condition.**  
   The [uniform Galois estimate](../deobfuscated/Arithmetic/project-zilber-pink/src/P/EventuallyUniformGaloisEstimate_M96381.lean#L31) obtains explicit unit-ratio bounds from a fixed-subfield valuation, passes their witnesses to `theta_generation_of_finite_encoding`, and applies `sharp_mordell_bounds_of_abs_value_and_growth`. This delivers `ArithmeticAlgebra.Q.number_field_zeta_condition`, the third required input.

5. **Discharge every shared hypothesis.**  
   The preceding implications all accept the same finite-scale hypotheses. The [specialization theorems](../deobfuscated/Arithmetic/project-zilber-pink/src/P/HomogeneousSumEqModIffAevalEq_M90928.lean#L8-L11) supply the proved term `DedekindArithmetic.both` to each implication, closing the bounded-form estimate and all three final inputs.

6. **Recover the exact public statement.**  
   The [translation theorems](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeightsDefinitions.lean#L224-L260) extract the two pure conclusions and identify the mixed conclusion through an equivalence. The [proved wrapper](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeightsProvedC.lean#L4-L5) applies `ZilberPinkHeights_1.of` to the three closed proofs. The result is `ZilberPinkHeights.Statement` with **zero open hypotheses**.

## 4. Verification & Reproducibility

| Project | Build target | Verified theorem | Axiom receipt |
|---|---|---|---|
| `project-zilber-pink` | `Statements.ZilberPinkHeightsProvedC` | [`ZilberPinkHeightsProofC.statement_proved_2`](../deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeightsProvedC.lean#L4-L5) | [Verified dependencies](../receipts/axioms/project-zilber-pink__ZilberPinkHeightsProvedC.txt) |

The verified theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

Rebuild from the `project-zilber-pink` root:

```sh
lake build Statements.ZilberPinkHeightsProvedC
```
