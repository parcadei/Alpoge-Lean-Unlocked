# Sharp Mordell Conjecture

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · `project-02`

## 1. What the Theorem Asserts

The sharp Mordell conjecture bounds the **disc height of a marked curve by its conductor**, with leading coefficient arbitrarily close to $1$. The distinction between a general linear bound and a sharp one matters: an additive constant can absorb a fixed error, but it cannot absorb a fixed excess in the slope as the conductor grows.

Let $F$ be a number field and $P=(C,x,\Delta)$ a [curve–divisor pair](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean#L326-L350) over $F$. Here $C$ is a smooth curve of genus $\gamma$, $x$ is an $F$-rational basepoint, and $\Delta$ is a finite set of closed points disjoint from $x$. Put

$$
d=\deg\Delta=\sum_{y\in\Delta}[\kappa(y):F],
\qquad n=d+1.
$$

Thus $n$ counts the basepoint together with the remaining marks **by residue degree**, not simply by the number of closed points. The [genus](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean#L241-L274) is the dimension over $F$ of the space of Kähler differentials regular at every point of $C$.

### The explicit height–conductor inequality

For every $\gamma,n\in\mathbb N$ satisfying

$$
1\le n,\qquad 3<2\gamma+n,
$$

and every $r,s\in\mathbb N$ and $\varepsilon\in\mathbb R$ satisfying

$$
r\le s,\qquad \gamma+n\le s+1,\qquad 1\le\varepsilon(s+1),
$$

the following holds for **every** number field $F$ with $[F:\mathbb Q]\le r$ and every pair $P$ over $F$ of genus $\gamma$ and divisor degree $n-1$:

$$
\boxed{
H(P)\le (1+\varepsilon)\operatorname{cond}(P)
       +\operatorname{ack}(19,s+5).
}
$$

Here $H(P)$ is the disc height, represented internally by `coefficient_height_bound_2 F P`. The conductor belongs to the *pair*: [good reduction](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean#L326-L344) requires étale reduction of the marked locus $\{x\}\cup\Delta$, not merely smooth proper reduction of the underlying curve.

The [formal growth condition](../deobfuscated/Arithmetic/project-02/src/P/SharpMordellGrowthOfSharpMordellBound_M68378.lean#L6-L8) includes both the requisite height-parameter condition and this uniform inequality. Its numerical hypotheses have two useful interpretations:

- **Hyperbolicity:** $2\gamma+d>2$. In genus zero this requires $d\ge3$; in genus one it requires $d\ge1$; in genus at least two the divisor may be empty.
- **Uniformity:** for any prescribed $\varepsilon>0$, one may take $r=[F:\mathbb Q]$ and $s=\max\{r,\gamma+d,\lceil1/\varepsilon\rceil\}$. The additive error then depends only on the field degree, genus, divisor degree and tolerance, not on the particular pair.

The Ackermann term is explicit and computable, though enormous. The sharpness concerns the coefficient of the conductor, not the numerical size of the additive error.

### The companion bounds

The full statement also gives computable bounds through a hierarchy of [iterated jumps](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean#L9-L14). Writing $G^{\circ k}$ for $k$-fold composition, define

$$
G_0(b)=\operatorname{ack}(4b+21,b+5),\qquad
J(G)(b)=G^{\circ(G^{\circ99}(b))}(b),\qquad
G_{k+1}=J(G_k).
$$

Thus the first 99 iterations determine *how many times* to iterate $G$ again, starting afresh at $b$. The resulting function $G_k$ is `nestedBound k`.

| Formulation | Diagonal error | Parameter range |
|---|---|---|
| [Pointed-curve heights](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean#L62-L75) | $G_{22}(s)$ | $0<g\le s$ |
| [Marked-point and divisor heights](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean#L195-L203) | $G_{23}(s)$ | $0<g$, $g+n\le s$ |
| [Sharp disc-height bound](../deobfuscated/Arithmetic/project-02/src/P/MordellBoundTwentyFour_M81726.lean#L7) | $G_{24}(s)$ | Sharp diagonal formulation |

The diagonal tolerance is $1/(s+1)$. In the marked-point formulation, $n$ indexes the additional marks, whereas in the explicit inequality above it includes the basepoint.

## 2. The Core Mathematical Strategy

The proof separates three problems that a single height inequality can obscure: **what the height measures, where the quantitative bound comes from, and why its slope survives the passage to arbitrary tolerances.**

### From a marked curve to local expansions

A rational basepoint gives access to the function field through a Laurent expansion. The [expansion condition](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean#L294-L295) requires an element of order one and identifies the local ring at $x$ with the functions of nonnegative order. In the corresponding [pointed-curve algebra](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean#L44-L56), the genus counts the missing pole orders.

These expansions retain quantitative information. A disc with scale $\mu\ne0$ preserves the order of each function $f$ and transforms its leading coefficient by

$$
\operatorname{lc}(\iota f)
=\mu^{\operatorname{ord}(f)}\operatorname{lc}(f),
$$

with coefficients transported to the extension field. The height conditions assemble such local data at finite and infinite places.

The divisor also has a concrete algebraic description. Its [vanishing ideal](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean#L346-L350) consists of functions regular away from $x$ that vanish at every point of $\Delta$. When a function $u$ generates the function field over $F$ and has a pole at $x$, the polynomial formulation asks for a monic $f$ such that $f\mid p$ precisely when $p(u)$ vanishes along $\Delta$.

### Why the infimum is a genuine height

The catch is that a definition by infimum does not itself produce an admissible bound or a lower bound. The proof obtains both from a common model of the pair.

For the model parameter $w$, arithmetic descent supplies an admissible height bound, while a comparison estimate gives $w\le h+c$ for every admissible $h$. Consequently the set of admissible bounds is nonempty and lies above $w-c$. The [greatest-lower-bound theorem](../deobfuscated/Arithmetic/project-02/src/P/NumberFieldPolynomialStatement_M86019.lean#L12-L18) therefore identifies its infimum with $H(P)$, without assuming that the infimum is attained.

### Where the sharp constant enters

The quantitative argument combines [line and cover estimates](../deobfuscated/Arithmetic/project-02/src/P/SharpMordellBoundAckAddFive_M05158.lean#L8-L14) under a field-compatibility condition. The line estimate requires a comparison of iterated bounds; the cover estimate supplies the positive-genus input. Ackermann monotonicity brings both under the same function $s\mapsto\operatorname{ack}(19,s+5)$.

Crucially, this is a separate quantitative argument, not a claim that the level-24 jump bound is dominated by the displayed Ackermann term. Once the scaled estimate is available, passing to arbitrary $\varepsilon$ costs nothing further because the conductor is nonnegative.

## 3. Step-by-Step Proof Spine

### 1. Establish the polynomial reduction and the height comparison

The [arithmetic descent argument](../deobfuscated/Arithmetic/project-02/src/P/NumberFieldPolynomialStatement_M86019.lean#L8-L10) proves `number_field_polynomial_statement`. Combining this reduction with `sharp_mordell_conjecture_holds_2` yields `sharp_mordell_condition_holds_1`, the parameter condition needed in the final growth theorem.

For an individual hyperbolic pair, [the same module](../deobfuscated/Arithmetic/project-02/src/P/NumberFieldPolynomialStatement_M86019.lean#L12-L18) uses `exists_field_model_of_saturation` to choose a model in an étale marked family. Applying the two estimates to that same model gives the upper witness and uniform lower bound needed for `number_field_pair_relation`.

### 2. Produce the scaled Ackermann estimate

The [explicit bound theorem](../deobfuscated/Arithmetic/project-02/src/P/SharpMordellBoundAckAddFive_M05158.lean#L8-L12), `sharp_mordell_bound_ack_add_five`, invokes `field_estimate_of_line_and_cover_bounds` with the general sharp bound and field compatibility.

The two inputs come from different components of `height_ackermann_bounds_iff_sharp_mordell`. For the line input, `combine_iterate_bounds` and `ack_mono_left` reconcile the numerical estimates. The positive-genus component supplies the cover input directly. The result is the scaled bound with error $\operatorname{ack}(19,s+5)$, from which [the field iterate bound](../deobfuscated/Arithmetic/project-02/src/P/SharpMordellBoundAckAddFive_M05158.lean#L14) follows as well.

### 3. Pass from the diagonal slope to every admissible tolerance

The [growth conversion](../deobfuscated/Arithmetic/project-02/src/P/SharpMordellGrowthOfSharpMordellBound_M68378.lean#L10-L14) works for an arbitrary error function $G$. Since $[F:\mathbb Q]\le r\le s$, the scaled estimate applies at level $s$ and gives

$$
H(P)\le\left(1+\frac1{s+1}\right)\operatorname{cond}(P)+G(s).
$$

The hypothesis $\varepsilon(s+1)\ge1$ gives $1/(s+1)\le\varepsilon$. Multiplying by the nonnegative conductor preserves this inequality, so the desired slope follows with **exactly the same additive error**.

Specializing $G(s)=\operatorname{ack}(19,s+5)$ proves [`ackermann_mordell_bound`](../deobfuscated/Arithmetic/project-02/src/P/AckermannMordellBound_M90027.lean#L6-L9). The same scaled estimate also yields the companion chain-growth theorem `growth_condition_shifted_ackermann`.

### 4. Derive the iterated-jump and point-height bounds

In parallel, the level-24 scaled estimate gives both the [sharp diagonal bound](../deobfuscated/Arithmetic/project-02/src/P/MordellBoundTwentyFour_M81726.lean#L7) and the [chain-growth bound](../deobfuscated/Arithmetic/project-02/src/P/MordellBoundSpec_M82784.lean#L7-L10). The latter implies the number-field point-bound condition `number_field_bound_9`.

For the [level-22 point-height argument](../deobfuscated/Arithmetic/project-02/src/P/MordellGrowthConditionHolds_M12030.lean#L10-L18), the proof unfolds two successive jumps. Computability follows by applying the effective height construction twice. The height estimate itself combines a prime-power window and a stable lift with absolute-value estimates, universal chart overlap, polynomial and valuation bounds, and a comparison of a filtered piece with a homogeneous image. The resulting height bound also gives the counting condition `point_height`.

### 5. Assemble the full statement without residual hypotheses

The [master equivalence `sta_101`](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjectureProved.lean#L13-L47) organizes the results into eight groups: explicit inequalities, the sharp inequality, comparisons, explicit constants, Ackermann bounds, auxiliary inequalities, families and rings.

The [final theorem `statement_proved_2`](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjectureProved.lean#L49-L57) applies this equivalence in reverse and supplies all 26 component proofs. In particular, the field-model, descent and quantitative estimates used in the argument are proved inputs, not outstanding conjectural assumptions.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-02` | [`Statements.SharpMordellConjectureProved`](../deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjectureProved.lean#L1-L59) | [Verified dependencies](../receipts/axioms/project-02__SharpMordellConjectureProved.txt) |

Both `SharpMordellConjectureProof.sta_101` and `SharpMordellConjectureProof.statement_proved_2` depend exclusively on `propext`, `Classical.choice` and `Quot.sound`. **No open conjectural hypotheses remain.**

Rebuild from the `project-02` project root:

```bash
lake build Statements.SharpMordellConjectureProved
```
