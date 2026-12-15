# Uniform Mordell Count Sharp

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified in `project-03` and `project-08` · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## 1. What the Theorem Asserts

How many rational points can a curve of fixed genus have over a number field of fixed degree? And if it has sufficiently many points, how complicated an equation is needed to describe its function field?

The [formal statement `UniformMordellCountSharp.Statement`](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L107-L114) answers both questions. It gives a uniform point count at Ackermann level 11 and a conditional bound on the degrees and coefficient heights of a plane equation at level 18.

Let $F$ be **any number field** and let $C \to \operatorname{Spec} F$ be **any smooth, proper, geometrically integral curve** of relative dimension one. Write

$$
K=F(C), \qquad g=\operatorname{genus}(C)\ge 2, \qquad
d=[F:\mathbb Q], \qquad \Delta_F=\operatorname{discr}(F).
$$

The [formal definitions](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L65-L86) take $C(F)$ to be the set of sections of the structure morphism. Its cardinality is measured in the extended natural numbers, so finiteness is a conclusion rather than an assumption.

### `Count` — a uniform bound on rational points

Every such curve satisfies

$$
\boxed{\#C(F)\le \operatorname{ack}(11,\,g+d+5).}
$$

The [counting assertion](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L90-L91) therefore gives a single finite ceiling for all curves and fields with the same $g+d$. Neither a defining equation for $C$ nor the discriminant of $F$ enters the bound.

### `Model` — bounded equations from sufficiently many points

Define the [level-18 bound `strongBound`](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L45-L49) by

$$
B(n)=\operatorname{ack}(18,\,n+5).
$$

If **$\#C(F)>B(g)$**, then there exist a polynomial $P\in F[T][Y]$ and elements $t,y\in K$ such that

$$
t\text{ is transcendental over }F,\qquad
K=F(t,y),\qquad P(t,y)=0,
$$

$$
0<\deg_Y P=[K:F(t)].
$$

These [five model conditions](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L28-L33) say more than that $t$ and $y$ satisfy a polynomial relation. Because $y$ generates $K$ over $F(t)$, the degree equality makes $P(t,Y)$ a scalar multiple of the minimal polynomial of $y$ over $F(t)$.

The [model assertion](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L101-L103) requires the **same polynomial** to satisfy

$$
\boxed{
\deg_T P,\ \deg_Y P\le B(g),\qquad
h(P)\le B(g+d)\bigl(1+\log|\Delta_F|\bigr).
}
$$

The [degree constraint](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L35) bounds each variable separately, not the total degree. Writing $P=\sum_{i,j}a_{ij}T^jY^i$, the [polynomial height](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L38-L39) is

$$
h(P)=\sum_{a_{ij}\ne 0}h_{\mathrm{abs}}(a_{ij}),
\qquad
h_{\mathrm{abs}}(a)=\frac{\operatorname{logHeight}_1(a)}{d}.
$$

Thus the height is a sum of [normalized logarithmic coefficient heights](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L15), not the projective height of the coefficient vector.

The distinction between the parameters matters: the point threshold and both degree bounds depend **only on the genus**. The field degree and discriminant enter the height estimate, while only the field degree enters the unconditional point count.

## 2. The Core Mathematical Strategy

Classical Mordell finiteness concerns one curve over one number field. Finiteness alone gives no common ceiling as the curve and field vary. Likewise, the existence of function-field generators gives no uniform control over the heights of their defining relations.

The proof addresses these two quantitative problems in the function field $K/F$. To recover the stated results for curves, it must first identify exactly which invariants survive passage to that field.

### Recovering genus and rational points without loss

For each scheme point $x\in C$, let $A_x\subseteq K$ be the image of the local ring $\mathcal O_{C,x}$ in the function field. The [differential construction](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L55-L63) forms the subspace of Kähler differentials

$$
V_x=\operatorname{span}_F\{c\,du:c,u\in A_x\}
\subseteq\Omega_{K/F}.
$$

Regularity everywhere means membership in every $V_x$. Accordingly, the [formal genus](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L78-L84) is

$$
g=\dim_F\left(\bigcap_{x\in C}V_x\right).
$$

The geometric comparison identifies this intersection with the differential submodule used on the function-field side. Taking dimensions gives equality of genera. A separate equivalence identifies scheme sections with function-field points, giving equality of cardinalities.

Both equalities are essential: the first preserves the argument of the Ackermann function, while the second preserves both the upper bound in `Count` and the **strict lower bound** in `Model`.

### Two arithmetic estimates, two different conclusions

For the count, the [arithmetic construction](../deobfuscated/Arithmetic/project-03/src/P/IntegralityAndDegreeGrowthBounds_M92690.lean#L25-L40) combines degree–height bounds with polynomial integrality estimates. It derives an integral-height condition from a trace estimate, compatibility of absolute values and valuations, a tower-pairing reduction, and curve integrality.

The construction then organizes the necessary growth comparisons through iterates of `jump_1`. Its three theta-locus inputs use respectively one, five, and one further jumps from base iterates one, one, and six. Their [Ackermann specializations](../deobfuscated/Arithmetic/project-03/src/P/IntegralityAndDegreeGrowthBounds_M92690.lean#L42-L52) yield:

| Ackermann level | Result obtained |
|---|---|
| 7 | Polynomial integrality growth bound |
| 11 | Function-field point-count growth bound and a companion natural-number growth bound |
| 12 | $p$-adic coordinate-fiber bound |

The count uses the level-11 component directly. The larger level-12 estimate is a companion conclusion, not an additional operation applied to the point bound.

For the model, a separate [intermediate-field height estimate](../deobfuscated/Arithmetic/project-08/src/P/DegreeBoundSpec_M25770.lean#L9) takes the abundance of function-field points as input. It supplies generators and a defining relation together with the required degree and height inequalities. Because the geometric comparison preserves the function field itself, these witnesses need no further change of coordinates.

## 3. Step-by-Step Proof Spine

1. **Establish the geometric comparison in both projects.**  
   The model-lifting construction includes the [existence of a separating transcendental element](../deobfuscated/Arithmetic/project-03/src/P/DifferentialMembershipIff_M38697.lean#L92-L93). In both [project-03](../deobfuscated/Arithmetic/project-03/src/P/DifferentialMembershipIff_M38697.lean#L181-L183) and [project-08](../deobfuscated/Arithmetic/project-08/src/P/DifferentialMembershipIff_M38697.lean#L181-L183), applying `model_lifting_principles_1.top` to `finite_condition_of_radial_contraction` proves the geometric auxiliary hypotheses. Projecting `differential_membership_iff` supplies the comparison needed by both branches.

2. **Extract precisely the invariants required by the arithmetic estimates.**  
   The [counting comparison](../deobfuscated/Arithmetic/project-03/src/P/UniformMordellCountBoundAckermann_M64130.lean#L7-L10) and the [model comparison](../deobfuscated/Arithmetic/project-08/src/P/ExistsBoundedIntegralVectors_M46015.lean#L11-L14) each recover three facts: $K/F$ is a curve function field, its genus equals $g$, and its point set has cardinality $\#C(F)$. The proofs apply `finrank` to the differential-submodule equality and `ENat.card_congr` to the point equivalence.

3. **Derive the level-11 function-field estimate in `project-03`.**  
   The [theta-locus argument](../deobfuscated/Arithmetic/project-03/src/P/IntegralityAndDegreeGrowthBounds_M92690.lean#L25-L40) proves degree bounds for every positive jump iterate. Applying the polynomial-bound implication at the first iterate yields the growth condition needed for counting. The [explicit specialization](../deobfuscated/Arithmetic/project-03/src/P/IntegralityAndDegreeGrowthBounds_M92690.lean#L42-L46) then projects the `.degree` field of `exists_arithmetic_estimate_threshold`, proving `ackermann_growth_condition` for $n\mapsto\operatorname{ack}(11,n+5)$.

4. **Transfer the count back to the curve.**  
   The [counting assembly](../deobfuscated/Arithmetic/project-03/src/P/UniformMordellCountBoundAckermann_M64130.lean#L12-L17) rewrites the genus hypothesis and the desired bound using the comparison from step 2. Substituting the point-cardinality equality completes the inequality. The [public counting proof](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharpProvedC.lean#L12-L36) checks that the curve conversions preserve the defining data and genus, then transfers the result to `Count`.

5. **Use the strict point surplus to obtain the model in `project-08`.**  
   The [model transfer lemma](../deobfuscated/Arithmetic/project-08/src/P/ExistsBoundedIntegralVectors_M46015.lean#L21-L24) rewrites $g\ge2$, the hypothesis $B(g)<\#C(F)$, and the desired bounds in function-field terms. The [theorem `strong_bound_spec`](../deobfuscated/Arithmetic/project-08/src/P/DegreeBoundSpec_M25770.lean#L9) supplies both proved inputs: the geometric comparison and `intermediate_field_growth_strong_bound`.

6. **Recover the exact public model predicate.**  
   The [public model proof](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCountSharpProvedM.lean#L33-L58) checks definitional equality of the coefficient height, degree constraint, polynomial height, and level-18 bound. It then matches all five fields of `IntegralProjectiveFamily` with those of `IsModel`, retaining the original witnesses $P,t,y$ and both inequalities.

The two branches thus establish the two conjuncts independently. Neither leaves a geometric comparison, arithmetic growth estimate, or auxiliary conjecture as an open hypothesis.

## 4. Verification & Reproducibility

The [statement `Count ∧ Model`](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean#L107-L114) is verified through two proved targets in separate Lake packages.

| Project | Conjunct | Verified target | Axiom receipt |
|---|---|---|---|
| `project-03` | `Count` | [`Statements.UniformMordellCountSharpProvedC`](../deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharpProvedC.lean#L33-L36) | [Receipt](../receipts/axioms/project-03__UniformMordellCountSharpProvedC.txt) |
| `project-08` | `Model` | [`Statements.UniformMordellCountSharpProvedM`](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCountSharpProvedM.lean#L53-L58) | [Receipt](../receipts/axioms/project-08__UniformMordellCountSharpProvedM.txt) |

The final theorems `UniformMordellCountSharpProofC.statement_proved_2` and `UniformMordellCountSharpProofM.statement_proved_2` depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Rebuild each target from its respective project root:

```sh
# project-03 (Count)
lake build Statements.UniformMordellCountSharpProvedC

# project-08 (Model)
lake build Statements.UniformMordellCountSharpProvedM
```
