# Uniform Mordell Count

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project `project-08`

## 1. What the Theorem Asserts

Faltings's theorem gives finiteness of the set of rational points on each curve of genus at least two over a number field. The uniformity question asks for more: **can one bound the number of points without knowing the curve or the field individually?**

The theorem gives an explicit affirmative answer. Let $F$ be any number field of degree $d=[F:\mathbb Q]$, and let $C/F$ be any smooth, proper, geometrically integral curve of genus $g$. Then

$$
\boxed{g\ge 2 \quad\Longrightarrow\quad \#C(F)\le B(g+d),}
$$

where $B:\mathbb N\to\mathbb N$ is the specific function defined below.

In particular, the bound requires no information about the discriminant of $F$, the height of a defining equation for $C$, or the Mordell–Weil rank of its Jacobian. Even the genus and field degree enter only through their sum.

### The explicit bound

Write $G^{\circ n}$ for the $n$-fold iterate of a function $G:\mathbb N\to\mathbb N$, with $G^{\circ 0}$ the identity. Starting from the Ackermann function, define

$$
A(b)=\operatorname{ack}(4b+21,\,b+5),
\qquad
J(G)(b)=G^{\circ(G^{\circ 99}(b))}(b).
$$

The prescribed bound is

$$
\boxed{B=J^{\circ 16}(A).}
$$

There are two distinct levels of iteration here. To evaluate a single jump at $b$, first compute $m=G^{\circ 99}(b)$, then start again at $b$ and apply $G$ exactly $m$ times. The sixteen outer iterations repeat this entire transformation **on functions**, not on the argument $b$.

These are precisely the definitions of [`jump` and `degreeBound`](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCount.lean#L12-L19). The [formal statement](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCount.lean#L62-L71) fixes this particular bound rather than quantifying existentially over possible bounds.

### What counts as a curve, a genus, and a point?

The statement uses intrinsic scheme-theoretic definitions throughout.

- **Curve.** The structure morphism $\pi:C\to\operatorname{Spec}F$ is smooth of relative dimension one, proper, and geometrically integral ([`SmoothCurve`](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCount.lean#L37-L42)).
- **Genus.** Write $K=F(C)$ and regard each local ring $\mathcal O_{C,x}$ through its image in $K$. Inside the space of Kähler differentials $\Omega_{K/F}$, form the subspace

  $$
  W_C=\bigcap_{x\in C}
  \operatorname{span}_F\{c\,du:c,u\in\mathcal O_{C,x}\}.
  $$

  Thus a rational differential belongs to $W_C$ precisely when it is regular at every point. The genus is $g=\dim_F W_C$ ([local differential spaces](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCount.lean#L27-L35) · [function field and genus](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCount.lean#L48-L56)).
- **Rational point.** A point is a morphism $s:\operatorname{Spec}F\to C$ satisfying $\pi\circ s=\operatorname{id}_{\operatorname{Spec}F}$ ([`Point`](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCount.lean#L58)).

The inequality uses the extended natural cardinality `ENat.card`, which takes the value $\infty$ on an infinite type. Because $B(g+d)$ is a natural number, the inequality proves finiteness and the numerical estimate simultaneously.

## 2. The Core Mathematical Strategy

The obstacle to uniformity is a change in quantifiers. Knowing that each individual $C(F)$ is finite does not rule out a sequence of curves with fixed $g+d$ and arbitrarily many rational points. The proof therefore needs a counting estimate whose numerical dependence is controlled **before** returning to any particular curve.

The argument obtains that estimate in the language of curve function fields. The catch is that the theorem counts sections of a scheme morphism, whereas the function-field estimate counts elements of a set attached to $K/F$. To transfer the estimate, one must identify both what is being counted and the genus at which the bound is evaluated.

### Two exact comparisons

Write $g_K$ for the function-field genus and $\mathcal P_F(K)$ for the function-field point set denoted by `poi_100 F C.field`. The [comparison theorem](../deobfuscated/Arithmetic/project-08/src/P/ExistsBoundedIntegralVectors_M46015.lean#L11-L14) establishes that $K/F$ is a curve function field and supplies

$$
g=g_K,
\qquad
\#C(F)=\#\mathcal P_F(K).
$$

The two equalities have different mathematical origins:

- **Genus is preserved because the differential spaces agree.** The proof starts with equality of two $F$-submodules of differentials and applies $\dim_F$ to that equality. It does not estimate one dimension in terms of the other.
- **Point count is preserved because the point types are equivalent.** The proof transports extended cardinality across a bijection. In particular, it does not need to assume finiteness to establish the comparison.

These exact identities are what make the transfer lossless. Neither the argument of $B$ nor the resulting upper bound needs a correction factor.

### Where uniformity enters

The quantitative input, `ackermann_growth_condition`, supplies the function-field counting estimate for the prescribed bound. For $g_K\ge 2$, the resulting calculation is

$$
\#C(F)
=\#\mathcal P_F(K)
\le B(g_K+d)
=B(g+d).
$$

The middle inequality carries the uniformity; the two equalities carry it back to the geometric statement.

The [central assembly theorem](../deobfuscated/Arithmetic/project-08/src/P/DegreeBoundSpec_M25770.lean#L4-L7) combines this proved counting estimate with the proved geometric comparison. Neither remains an open hypothesis.

## 3. Step-by-Step Proof Spine

The dependencies are easiest to follow from the geometric construction upward to the public theorem.

### Step 1 — Establish the geometric comparison principles

The proof first constructs a record of model-lifting principles. Its `adjoin_data_eq` component is supplied by `exists_separating_transcendental`, providing separating transcendental data for the function-field presentation ([model-lifting construction](../deobfuscated/Arithmetic/project-08/src/P/DifferentialMembershipIff_M38697.lean#L92-L93)).

Combining the model-lifting record with `finite_condition_of_radial_contraction` produces `GeometricAuxiliaryHypotheses`. From this larger collection of results, the proof extracts precisely the comparison package needed for counting, `CMFieldProperties_1`, through [`differential_membership_iff`](../deobfuscated/Arithmetic/project-08/src/P/DifferentialMembershipIff_M38697.lean#L181-L183).

### Step 2 — Extract the three facts needed for counting

For a given curve $C/F$, the [comparison lemma](../deobfuscated/Arithmetic/project-08/src/P/ExistsBoundedIntegralVectors_M46015.lean#L11-L14), `CMFieldProperties_1.exists_bounded_integral_vectors`, extracts three consequences of that package:

1. The extension $F(C)/F$ satisfies `IsCurveFunctionField`, so the function-field estimate applies.
2. Equality of differential submodules gives $g=g_K$ by applying `finrank F`.
3. An equivalence of point types gives $\#C(F)=\#\mathcal P_F(K)$ by `ENat.card_congr`.

The first fact makes the estimate applicable; the other two identify its input and output with the quantities in the theorem.

### Step 3 — Transfer an arbitrary counting bound

The [transfer lemma `mordell_bound_of_growth`](../deobfuscated/Arithmetic/project-08/src/P/ExistsBoundedIntegralVectors_M46015.lean#L16-L19) works for any $G:\mathbb N\to\mathbb N$ satisfying the function-field estimate `unary_growth_condition_1 G`.

It rewrites the genus in **both** the hypothesis $2\le g$ and the goal $\#C(F)\le G(g+d)$. This gives the threshold $2\le g_K$ required by the estimate and puts the correct argument $g_K+d$ on the right-hand side. The cardinality equality then transports the resulting inequality back to $C(F)$.

Because this step uses equality rather than comparison, it requires no monotonicity assumption on $G$.

### Step 4 — Supply the explicit Ackermann bound

The [internal theorem `degree_bound_spec`](../deobfuscated/Arithmetic/project-08/src/P/DegreeBoundSpec_M25770.lean#L7) specializes the transfer lemma to `degreeBound_1`:

```lean
mordell_bound_of_growth differential_membership_iff ackermann_growth_condition
```

The first argument supplies the geometry established in Steps 1–2; the second supplies the quantitative estimate for $J^{\circ 16}(A)$. Together they prove the unconditional counting inequality for the internal presentation of smooth curves.

### Step 5 — Identify the result with the public statement

The [statement bridge](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCountProved.lean#L12-L19) proves by `rfl` that the public `degreeBound` and internal `degreeBound_1` are definitionally equal.

After rewriting this identity, `UniformMordellCount_1.points` identifies the two presentations of the curve-counting assertion. The resulting equivalence, `UniformMordellCountProof.sta_101`, carries the internal theorem directly to `UniformMordellCountProof.statement_proved_2`, with exactly the bound stated in Section 1.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-08` | [`Statements.UniformMordellCountProved`](../deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCountProved.lean#L1-L23) | [Verification receipt](../receipts/axioms/project-08__UniformMordellCountProved.txt) |

The receipt records the following axiom dependencies:

| Declaration | Axioms |
|---|---|
| `UniformMordellCountProof.bound` | `propext`, `Quot.sound` |
| `UniformMordellCountProof.sta_101` | `propext`, `Classical.choice`, `Quot.sound` |
| `UniformMordellCountProof.statement_proved_2` | `propext`, `Classical.choice`, `Quot.sound` |

The final theorem depends only on these standard Lean axioms. No additional geometric, arithmetic, or conjectural hypothesis remains.

To rebuild from the `project-08` root:

```sh
lake build Statements.UniformMordellCountProved
```
