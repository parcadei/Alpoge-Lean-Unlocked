# Uniform Bombieri–Lang

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project `project-04`

## 1. What the Theorem Asserts

How much of an algebraic set can its rational points occupy?
The uniform Bombieri–Lang theorem gives three answers: a polynomial that confines the points to a proper closed subset, a covering by irreducible pieces that admit no nontrivial general-type quotient, and, under a stronger geometric hypothesis, a bound on the number of points themselves.

All three conclusions share **one explicit Ackermann bound**. Their conjunction is the formal statement [`UniformBombieriLang.Statement`](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L99-L100).

### The arithmetic and geometric parameters

Let $k$ be any algebraically closed field of characteristic zero. Fix $\sigma,N\in\mathbb N$ with $N\leq\sigma$, and choose any subset $t\subseteq k$ algebraically independent over $\mathbb Q$. Put $F=\mathbb Q(t)$.

Consider any intermediate field $F\subseteq K\subseteq k$ and any algebraic set $X\subseteq k^N$ satisfying

- $\operatorname{rank}_F K\leq\sigma$;
- $X$ is the common zero locus of a family of polynomials in $k[x_1,\ldots,x_N]$ of total degree at most $\sigma$.

The second condition is [`CutOutInWeight σ X`](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L66-L67). It bounds the degrees of the defining equations, not their number, and does not require their coefficients to lie in $K$.

Write [$X(K)=X\cap K^N$](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L74). For every choice of the data above, the [uniformity quantifier](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L86-L88) prescribes the same bound

$$
B=\operatorname{ack}(23,\sigma+1).
$$

In particular, there is no separate bound on the cardinality of $t$, the heights of the defining coefficients, or the complexity of a rational map witnessing domination.

### What general type and domination mean here

The formalization expresses general type directly in the function field, using derivations and discrete valuations rather than a chosen smooth projective model.

A field extension $W/k$ satisfies [`GeneralType k W`](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L42-L48) if it is finitely generated and admits a transcendence basis $z_1,\ldots,z_n$, $k$-derivations $D_1,\ldots,D_n$ of $W$ with $D_i(z_j)=\delta_{ij}$, an integer $m>0$, and an element $g\in W^\times$ such that $g$ and every $gz_i$ are regular in the following sense.

For each $h\in\{g,gz_1,\ldots,gz_n\}$ and every discrete valuation subring $\mathcal O\subseteq W$ containing $k$, there must exist $a,u_1,\ldots,u_n\in\mathcal O$ such that

$$
h=a\det\!\bigl(D_i(u_j)\bigr)_{1\leq i,j\leq n}^{\,m}.
$$

The determinant is the change-of-differentials factor. Thus the regularity test concerns the pluricanonical form with coefficient $h$, not merely whether $h$ belongs to $\mathcal O$. Requiring both $g$ and the $gz_i$ makes the transcendence basis recoverable as ratios of regular pluricanonical forms.

To describe domination, write $I(X)$ for the ideal of polynomials over $k$ vanishing on $X$. For $e\in\mathbb N$, the condition [`Dominates e X`](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L69-L72) requires an extension $L/k$ and a tuple $\xi\in L^N$ whose polynomial relations are **exactly** $I(X)$, together with polynomials $a_1,\ldots,a_e,b$ of total degree at most $e$ such that

$$
W=k\left(\frac{a_1(\xi)}{b(\xi)},\ldots,\frac{a_e(\xi)}{b(\xi)}\right)
\ne k,
\qquad W/k\text{ is of general type}.
$$

The exactness of the relations makes $\xi$ a generic point of $X$. The field $W$ therefore describes a nontrivial general-type quotient of its function field in the geometric sense of a dominant rational map.

### The three conclusions

**1. Polynomial confinement — [`Uniform`](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L90).**  
If `Dominates e X` holds for some $e\in\mathbb N$, there is a polynomial $P\in k[x_1,\ldots,x_N]$ satisfying

$$
\deg P\leq B,\qquad P\notin I(X),\qquad P|_{X(K)}=0.
$$

Consequently, $X(K)\subseteq X\cap V(P)\subsetneq X$. The bound controls the degree of the separating polynomial itself, independently of $e$.

**2. Geometric covering — [`Lang`](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L92).**  
Without any domination hypothesis on $X$, there exists a family $\mathcal Z$ of at most $B$ subsets of $X$ such that

$$
X(K)\subseteq\bigcup_{Z\in\mathcal Z}Z.
$$

Every $Z\in\mathcal Z$ is [nonempty, irreducible and closed in $X$](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L19-L23), is cut out in $k^N$ by equations of total degree at most $B$, and satisfies $\neg\operatorname{Dominates}(e,Z)$ for every $e\in\mathbb N$.

**3. Point counting — [`Count`](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean#L94-L95).**  
Suppose that for every field extension $L/k$ and every tuple $\xi\in L^N$ satisfying $P(\xi)=0$ for all $P\in I(X)$, the field $k(\xi_1,\ldots,\xi_N)$ is of general type over $k$. Then

$$
\lvert X(K)\rvert\leq B.
$$

Unlike domination, this hypothesis allows $\xi$ to satisfy additional polynomial relations. It therefore tests the function fields of irreducible subvarieties of $X$, not just the generic points of its components.

## 2. The Core Mathematical Strategy

The classical obstruction to uniformity is that **qualitative non-density supplies no degree bound**. Even if one knows that $X(K)$ lies in a proper closed subset, the equations describing that subset might become arbitrarily complicated as $X$ and $K$ vary.

Domination introduces a second difficulty. Pulling back an equation along a rational map ordinarily introduces the degrees of its numerators and denominator. Here those degrees are controlled by $e$, but the final bound must forget $e$ altogether.

The formal proof brings three kinds of mathematical information together in its [central assembly](../deobfuscated/Arithmetic/project-04/src/P/Points_M84170.lean#L5-L8):

- **Algebraic complexity.** Results on dehomogenization coefficients and uniform algebraic bounds supply the algebraic inputs to a compatible lattice-action lift.
- **Valuations.** A valuation-extension principle enters that same lift. A further result on valued polynomial extensions is then supplied to the resulting uniform-points theorem.
- **Arithmetic compatibility.** A congruence result based on nondegeneracy of the trace supplies the remaining input. A local-compatibility theorem converts the resulting statement into all three global conclusions simultaneously.

The geometric relationship between those conclusions is particularly transparent. A confining polynomial cuts an irreducible variety down to smaller dimension. A covering theorem must additionally control how many pieces arise and how complicated their equations become.

The counting hypothesis explains why the covering can then become a finite set of points. If a covering piece $Z$ had positive dimension, its generic tuple $\xi$ would generate a nontrivial field $k(\xi)/k$ of general type. The coordinate functions themselves, with common denominator $1$, would witness domination for sufficiently large $e$, contradicting the defining property of the cover. Thus every piece is a single point.

This explains the geometry of the three assertions. The formal proof packages their quantitative content together: it does not leave a separate uncontrolled iteration of degree bounds to be performed after confinement.

## 3. Step-by-Step Proof Spine

Read from the foundational inputs toward the public theorem, the proof has four stages.

### Step 1 — Prove the central uniform-points hypothesis

The [first assembly theorem](../deobfuscated/Arithmetic/project-04/src/P/Points_M84170.lean#L5-L6), `UniformPoints_1.BasicRelations.uniform_points_property`, proves `UniformPoints_1.Y.core_hypothesis_7`.

Its proof applies `UniformPoints_1.NumberFieldPlace_1.Y.compatible_lattice_action_lift` to three established results in `UniformBounds_1.Top`:

| Input theorem | Mathematical ingredient |
|---|---|
| `dehomogenization_coefficients` | Coefficients arising from passage to affine coordinates |
| `valuation_extension_principle_holds` | Extension of valuations |
| `uniform_algebra_bound` | Uniform algebraic bounds |

The important logical point is that the central hypothesis is itself a theorem. Its three inputs are supplied here, rather than imposed as additional assumptions on $X$ or $K$.

### Step 2 — Pass from local compatibility to the global conjunction

The [next theorem](../deobfuscated/Arithmetic/project-04/src/P/Points_M84170.lean#L7), `UniformPoints_1.BasicRelations.poi_100`, applies the result of Step 1 to two further proved inputs:

- `valued_polynomial_extension`;
- `w_arith.ProjectiveHeights_1.hom_congruence_of_trace_nondegenerate`.

The resulting proposition is precisely the input required by `compatibility_of_local_conditions`. Its conclusion is the conjunction `Uniform_1 ∧ Lang_1 ∧ Count_1`, so all three uniform bounds are now available with no open hypotheses.

### Step 3 — Extract the three mathematical conclusions

The [projection module](../deobfuscated/Arithmetic/project-04/src/P/Count_M99965.lean#L4-L6) separates that conjunction without changing any bound or introducing any new assumption.

| Conclusion | Proved Lean theorem | Projection from `poi_100` |
|---|---|---|
| Polynomial confinement | `h_arg_5873.exists_uniform_eventual_bound` | `.1` |
| Geometric covering | `h_arg_5873.height_pair_log_bound` | `.2.1` |
| Point counting | `h_arg_5873.count_1` | `.2.2` |

Despite its name, `height_pair_log_bound` has exactly the geometric covering assertion `Lang_1` as its type.

### Step 4 — Identify the internal theorem with the public statement

The [definition bridge](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLangProved.lean#L4-L16), `UniformBombieriLangProof.definitions_eq_2`, verifies by reflexivity that all eleven public definitions agree with their internal counterparts, including the valuation-theoretic regularity condition and the uniformity quantifier.

The [statement bridge and final export](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLangProved.lean#L18-L22) then identify the public statement with the conjunction of the three theorem types, again by reflexivity. The final theorem, `UniformBombieriLangProof.statement_proved_2`, transports their proofs across that equality.

Thus the explicit Ackermann bound and the full geometric hypotheses survive unchanged from the internal conjunction to the public theorem.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-04` | [`Statements.UniformBombieriLangProved`](../deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLangProved.lean#L1-L22) | [Verified axiom dependencies](../receipts/axioms/project-04__UniformBombieriLangProved.txt) |

The receipt confirms that `UniformBombieriLangProof.definitions_eq_2`, `UniformBombieriLangProof.sta_101`, and `UniformBombieriLangProof.statement_proved_2` each depend exclusively on `propext`, `Classical.choice`, and `Quot.sound`.

To rebuild the verified target from the `project-04` root:

```sh
lake build Statements.UniformBombieriLangProved
```
