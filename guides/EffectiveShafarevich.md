# Effective Shafarevich

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-02`

## 1. What the Theorem Asserts

The classical Shafarevich finiteness theorem says that, over a fixed number field, only finitely many isomorphism classes of curves of a given genus $g\ge 2$ have good reduction outside a prescribed finite set of primes. The effective theorem goes further: it gives **explicit simultaneous bounds on the degree and coefficient heights of a plane equation** for every such curve.

Let $F$ be any number field of degree $d=[F:\mathbb Q]$, let $C/F$ be a smooth, proper, geometrically integral curve of genus $g\ge 2$, and let $S$ be any finite set of nonzero prime ideals of $\mathcal O_F$. Suppose that $C$ has good reduction at every prime $\mathfrak p\notin S$.

Then there exist $x,y\in F(C)$ and an irreducible polynomial $G\in F[X,Y]$ such that

$$
F(C)=F(x,y),\qquad G(x,y)=0,
$$

with total degree bounded by

$$
\deg_{\mathrm{tot}}G\le 8g-8
$$

and coefficient heights bounded by

$$
\boxed{
\sum_{m\in\operatorname{supp}(G)}h(G_m)
\le
\operatorname{ack}(28,g+d+5)
\left(
1+\frac{1}{d}\sum_{\mathfrak p\in S}\log N\mathfrak p
+\log|\operatorname{disc}(F)|
\right).
}
$$

Here $G_m$ denotes the coefficient of the monomial indexed by $m$, $N\mathfrak p=\#(\mathcal O_F/\mathfrak p)$, and $\operatorname{ack}$ is the Ackermann function. The [absolute logarithmic height](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevich.lean#L11-L15) is normalized by $h(a)=\operatorname{logHeight}_1(a)/d$.

The two bounds separate geometry from arithmetic. The degree ceiling depends only on the genus. For fixed $g$ and $d$, the height ceiling grows linearly in the [arithmetic factor](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevich.lean#L29-L30)

$$
\mathcal C(F,S)
=
1+\frac{1}{d}\sum_{\mathfrak p\in S}\log N\mathfrak p
+\log|\operatorname{disc}(F)|.
$$

For example, over $\mathbb Q$ a genus-two curve with good reduction outside $S$ admits an equation of total degree at most $8$ and total coefficient height at most $\operatorname{ack}(28,8)(1+\sum_{p\in S}\log p)$.

Three details of the formal statement are important:

- **Plane model.** The generators recover the *entire* function field, so the plane equation is birational to $C$; the plane curve itself need not be smooth. The bound controls the **sum** of the individual nonzero coefficient heights, not the projective height of the coefficient vector ([`HasPlaneModel`](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevich.lean#L25-L27)).
- **Genus.** Writing $K=F(C)$, the formalization defines regular differentials inside $\Omega_{K/F}$ by intersecting the spaces of locally regular forms over all points of $C$. The genus is the $F$-dimension of that intersection ([local forms](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevich.lean#L42-L50), [curve and genus](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevich.lean#L52-L73)).
- **Good reduction.** At each $\mathfrak p\notin S$, there must exist a smooth proper scheme over the corresponding valuation ring whose generic fiber is identified with $C$ by a pullback square. The definition does not require a single model over the ring of $S$-integers ([`HasGoodReduction`, `IsGoodOutside`](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevich.lean#L75-L81)).

The [public statement](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevich.lean#L93-L100) specializes the general predicate `SmallModel` to the function $A(b)=\operatorname{ack}(28,b+5)$, evaluated at $b=g+d$.

## 2. The Core Mathematical Strategy

The central difficulty is that **good reduction is local, whereas a small plane equation is global**. At each prime outside $S$, the hypothesis supplies a smooth proper model, but those models do not come equipped with a common pair of rational functions $x,y$. Even after finding generators, one must control the arithmetic size of their polynomial relation.

Qualitative finiteness alone would allow one to take a maximum over finitely many chosen equations. It would not tell us how large that maximum can be in terms of $g$, $d$, the bad primes, and the discriminant.

The proof separates these difficulties into two inputs.

**The geometric input: pass between curves, fields, and local conditions.** A separating transcendental provides a rational subfield over which a one-variable function field is finite and separable. This gives a field-theoretic setting in which to study generators and differentials. The model-lifting argument combines its geometric principles with a finiteness theorem obtained from radial contraction, yielding the proved package [`GeometricAuxiliaryHypotheses`](../deobfuscated/Arithmetic/project-02/src/P/DifferentialMembershipIff_M38697.lean#L181-L195).

One can see why the differential information matters by unpacking the definition of genus. If $\mathcal O_{C,P}$ denotes the local ring viewed inside $K$, then the space whose dimension defines $g$ is

$$
\bigcap_{P\in C}
\operatorname{span}_F
\{\,a\,db : a,b\in\mathcal O_{C,P}\,\}
\subseteq\Omega_{K/F}.
$$

Thus genus can be recovered from regularity conditions inside the function field. The companion plane-model argument makes this connection concrete by comparing divisor bounds at every place and transporting the resulting genus across a field isomorphism.

**The numerical input: dominate the pointwise bound uniformly.** The effective-growth theorem accepts the geometric package together with a pointwise estimate. The [Ackermann specialization](../deobfuscated/Arithmetic/project-02/src/P/PlaneGenusIffIntermediateFieldEquation_M01366.lean#L4-L7) supplies that estimate through `effective_shafarevich_bound_ackermann`, producing precisely the multiplier $\operatorname{ack}(28,g+d+5)$.

The distinction between the two inputs is essential. The geometric theorem supplies the hypotheses under which the effective bound applies; the numerical theorem supplies its explicit growth rate. **Both are proved**, so neither survives as an additional assumption of the public theorem.

## 3. Step-by-Step Proof Spine

The direct proof runs from model lifting to effective growth and then to the public statement. A companion equivalence in the same module illustrates how the geometric input handles plane equations and genus.

### 1. Establish the geometric lifting principles

The [model-lifting construction](../deobfuscated/Arithmetic/project-02/src/P/DifferentialMembershipIff_M38697.lean#L92-L181) begins with the existence of a separating transcendental, supplied by `exists_separating_transcendental`, and assembles the results required by `ModelLiftingPrinciples`.

The resulting theorem, `model_lifting_principles_1`, has a top-level deduction that takes a finiteness input. Applying it to `finite_condition_of_radial_contraction` proves `independence_bounds_of_model_lifting_jump`, whose conclusion is the full geometric package.

The [ensuing projections](../deobfuscated/Arithmetic/project-02/src/P/DifferentialMembershipIff_M38697.lean#L183-L195) expose individual consequences, including differential membership and sections on punctured curves. The effective-growth argument uses the package as a whole.

### 2. Insert the pointwise Ackermann estimate

With the geometric hypotheses discharged, the [effective-growth assembly](../deobfuscated/Arithmetic/project-02/src/P/PlaneGenusIffIntermediateFieldEquation_M01366.lean#L4-L7) applies `effective_growth_of_pointwise_shafarevich_bound` to two arguments:

1. the geometric theorem `independence_bounds_of_model_lifting_jump`;
2. the pointwise estimate supplied by `effective_shafarevich_bound_ackermann`.

The conclusion, `effective_growth_ack_add_five`, establishes the internal growth condition for $b\mapsto\operatorname{ack}(28,b+5)$. Because the public bound evaluates this function at $g+d$, the shift by five gives exactly $g+d+5$.

### 3. Recover the public theorem

The [proved wrapper](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevichProved.lean#L1-L4) applies the reverse implication `EffectiveShafarevich_1.iff.2` to the internal growth theorem.

This yields `EffectiveShafarevichProof.statement_proved_2`, with conclusion `EffectiveShafarevich.Statement`. No further estimate or geometric assumption is introduced in this final passage.

### 4. Companion equivalence: recover a function field from a plane relation

The same geometric package also proves a [plane-equation correspondence](../deobfuscated/Arithmetic/project-02/src/P/PlaneGenusIffIntermediateFieldEquation_M01366.lean#L11). This is a companion result, not an additional premise of Step 2.

Over the algebraically closed base field $k$ denoted by `Alg_100`, suppose that $\Omega=k(x,y)$, that $x$ is transcendental over $k$, and that a nonzero polynomial $G$ satisfies $G(x,y)=0$.

If $y$ were transcendental over $k(x)$, then $x,y$ would be algebraically independent over $k$, contradicting the nonzero relation. Hence $y$ is algebraic over $k(x)$, and because it generates $\Omega$ over that field,

$$
[\Omega:k(x)]<\infty.
$$

This is the precise field-theoretic argument in [`sharp_mordell_of_plane_model`](../deobfuscated/Arithmetic/project-02/src/P/GenusEqIffExistsDifferentialBasis_M59770.lean#L16-L32). Algebraic closedness of $k$ then ensures that every element of $\Omega$ algebraic over $k$ already belongs to $k$, giving the constant-field condition needed to recover a smooth curve.

### 5. Companion equivalence: preserve genus when changing models

Recovering a smooth curve is only half the correspondence: one must also recover the inequality $g\ge 2$.

The [genus comparison](../deobfuscated/Arithmetic/project-02/src/P/GenusEqIffExistsDifferentialBasis_M59770.lean#L10-L14) identifies two descriptions of the same divisor-bounded space. For each divisor $D$, the functions satisfying

$$
v(f)\le \exp(D(v))\qquad\text{at every place }v
$$

already form the relevant subspace, so taking their $k$-linear span does not change it. Rewriting by this equality identifies the two internal genus predicates.

The [correspondence proof](../deobfuscated/Arithmetic/project-02/src/P/GenusEqIffExistsDifferentialBasis_M59770.lean#L34-L55) then obtains a smooth curve $C$ and a field isomorphism $e:k(C)\simeq_k\Omega$. Its inverse carries $x,y$ to generators of $k(C)$, and compatibility of polynomial evaluation with $e$ preserves the relation $G(x,y)=0$. The genus comparison transfers the lower bound $g\ge 2$.

Conversely, starting with the smooth curve and its generators, the proof recovers the field-theoretic genus predicate. Together these directions establish the [stated equivalence](../deobfuscated/Arithmetic/project-02/src/P/GenusEqIffExistsDifferentialBasis_M59770.lean#L7-L8), with irreducibility retained on both sides.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-02` | [`Statements.EffectiveShafarevichProved`](../deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevichProved.lean#L1-L4) | [Kernel axiom report](../receipts/axioms/project-02__EffectiveShafarevichProved.txt) |

The verified theorem `EffectiveShafarevichProof.statement_proved_2` depends only on `propext`, `Classical.choice`, and `Quot.sound`. There are **no open geometric or arithmetic hypotheses** beyond the assumptions in the theorem itself.

From the `project-02` directory, rebuild the verified target with:

```bash
lake build Statements.EffectiveShafarevichProved
```
