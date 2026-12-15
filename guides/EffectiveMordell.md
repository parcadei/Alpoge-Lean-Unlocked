# Effective Mordell

> **Verification status:** Lean `v4.34.1` (Mathlib `d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-03`

## 1. What the Theorem Asserts

Faltings's theorem guarantees that a smooth, proper curve of genus at least two over a number field has only finitely many rational points. **Effective Mordell** gives something stronger for a curve presented by a plane equation: an explicit upper bound on the height of each coordinate of every rational solution.

Let $k=\overline{\mathbb Q}$. For every $d,\delta\in\mathbb N$, consider the following data:

- A number field $K$ of degree $[K:\mathbb Q]=d$, with discriminant $\Delta_K$, and an embedding $i:K\hookrightarrow k$.
- A polynomial $G\in K[X,Y]$ of total degree at most $\delta$ and a real number $H$ such that $h(G_m)\le H$ for every coefficient $G_m$ of $G$.
- An irreducible polynomial $i(G)\in k[X,Y]$, obtained by applying $i$ to the coefficients of $G$, and a smooth, proper, geometrically integral curve $C/k$ of genus at least two with functions $x,y\in k(C)$ satisfying

$$
x\text{ transcendental over }k,\qquad
k(C)=k(x,y),\qquad
i(G)(x,y)=0.
$$

Then **every** $P=(P_0,P_1)\in K^2$ satisfying $G(P_0,P_1)=0$ obeys, for each $j\in\{0,1\}$,

$$
\boxed{
\begin{aligned}
h(P_j)\le {}&
(15\delta d)^{2\cdot 10^9 d}
\bigl(1+H+\log|\Delta_K|\bigr)\\
&+(15\delta d)^{4\cdot 10^{16} d}.
\end{aligned}
}
$$

Here $h$ is the absolute logarithmic height, normalized over a number field $F$ as [`logHeight₁ x / finrank ℚ F`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean#L13-L15). The same normalization applies to the coefficients and the point coordinates.

Two features of the [precise statement](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean#L109-L119) are worth emphasizing. The genus belongs to the smooth model, so the plane equation itself need not be nonsingular. And although the exponents are enormous, for fixed $d$ and $\delta$ the bound grows only linearly in $H+\log|\Delta_K|$.

The formalization proves this smooth-model version, [`JointStatement`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean#L114-L119), from a stronger two-part [`Statement`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean#L106-L107):

1. **Arithmetic:** [the same height bound](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean#L47-L52) under a valuation-theoretic genus condition on the function field.
2. **Geometry:** [an equivalence](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean#L101-L102) between that condition and the existence of the smooth model specified above.

## 2. The Core Mathematical Strategy

### From finiteness to a numerical ceiling

Knowing that the set of rational points is finite guarantees that their heights have a maximum, provided the set is nonempty. It does not tell us how to bound that maximum from the equation. The arithmetic proof instead works **one point and one coordinate at a time**.

The first step constructs auxiliary polynomial data $G',\alpha,\beta,\lambda$ with an integer parameter $2\le N\le\delta$. These data depend on the original equation and its height bound, but are chosen before the point and coordinate enter the [decisive case split](../deobfuscated/Arithmetic/project-03/src/P/EnergyGapLePerturbedNormSq_M87023.lean#L9-L18).

For each coordinate, there are then two possibilities:

- **Direct bound:** the coordinate already satisfies an estimate controlled by the original coefficient heights.
- **Specialized root:** there is a pair $(s,t)$ satisfying an auxiliary polynomial relation, together with an inequality controlling the original coordinate height in terms of $h(t)$.

The second possibility is useful because the auxiliary relation comes with a uniform height estimate. In particular, [the polynomial-size argument](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L38-L44) reduces the problem to an inequality of the form

$$
h(t)\le D(Q+1)S+J_0,
$$

where $S$ is the specialization height of the auxiliary data, $D$ is a polynomial degree bound, and $Q,J_0$ are uniform parameters. Thus the proof separates the contribution of the input heights from an additive term independent of them. Keeping these contributions separate is what allows the final bound to have two different exponents.

### Why the genus hypothesis has two formulations

The arithmetic argument uses places of a field $\Omega/k$. A [place](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean#L29-L32) is a surjective valuation with value group the multiplicative copy of $\mathbb Z$, with zero adjoined, trivial on $k^\times$.

For a finitely supported divisor $D$ on these places, write $L(D)$ for the $k$-span of the functions satisfying $v(f)\le\operatorname{exp}(D(v))$ at every place. In additive valuation notation, this is the familiar condition $\operatorname{ord}_v(f)+D(v)\ge0$.

The [valuation-theoretic genus](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean#L31-L37) is an integer $g\in\mathbb N$ for which there exists $N_0\in\mathbb Z$ such that, for every divisor $D$ of degree at least $N_0$,

$$
\dim_k L(D)+g=\deg D+1.
$$

On a smooth curve $C$, by contrast, the formalization starts with rational Kähler differentials. At each point $p$, it takes the $k$-span of the forms $c\,du$ with $c,u\in\mathcal O_{C,p}$, viewed inside the function field. Intersecting these spaces gives the [everywhere-regular differentials](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean#L62-L91):

$$
V_C=\bigcap_{p\in C}
\operatorname{span}_k\{c\,du:c,u\in\mathcal O_{C,p}\}
\subseteq\Omega^1_{k(C)/k},
\qquad g(C)=\dim_k V_C.
$$

The geometric proof identifies these two integers. Consequently, the genus detected by the eventual dimension of spaces of functions is exactly the genus measured by regular differentials. This is the bridge that makes the arithmetic estimate applicable to the stated smooth-model hypothesis.

## 3. Step-by-Step Proof Spine

### 1. Construct the auxiliary equation and the pointwise alternative

The [arithmetic reduction](../deobfuscated/Arithmetic/project-03/src/P/EnergyGapLePerturbedNormSq_M12426.lean#L8-L11) combines height estimates in towers of number fields with placewise absolute-value bounds, clearing of numerators and denominators, and approximation at prime ideals.

These ingredients establish `bivariate_point_height_alternative`. Its [application to the plane equation](../deobfuscated/Arithmetic/project-03/src/P/EnergyGapLePerturbedNormSq_M87023.lean#L9-L18) supplies both a bound on the auxiliary specialization height and the alternative for every $P_j$. The former is essential: without it, bounding $h(t)$ in terms of the auxiliary equation would merely replace one uncontrolled height by another.

### 2. Bound the specialized root uniformly

The [uniform parameter estimate](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L12-L36) computes the cardinalities of two auxiliary index sets as $5d+5$ and $2d+2$. Both fit within the common bound $10d$ because $d\ge1$. These cardinality estimates feed a finite-type estimate, which in turn supplies the parameters required by the polynomial-size bound.

The resulting [specialization estimate](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L38-L44) controls $h(t)$ by the specialization height and an additive constant. The arithmetic proof invokes the [weighted polynomial criterion](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L83-L84) with weight $a=28\delta^9$, so the auxiliary exponential base is $Y=15(28\delta^9)Nd$.

### 3. Transfer the estimate to the original coordinate

The advertised bound uses the smaller collection of parameters $X=15\delta d$ and $L=\log|\Delta_K|$. Because $N\le\delta$ and $d\ge1$, the [comparison of bases](../deobfuscated/Arithmetic/project-03/src/P/EnergyGapLePerturbedNormSq_M87023.lean#L19-L31) gives

$$
Y\le420\delta^{10}d\le X^{10}.
$$

The same argument bounds both $(\delta d+2)^{200}$ and $(\delta+2)^6$ by $X^{200}$. These are the factors that arise in controlling the auxiliary data and transferring the height estimate back to the original coordinate.

Replacing $Y$ by $X^{10}$ multiplies each auxiliary exponent by ten. The [remaining exponent comparisons](../deobfuscated/Arithmetic/project-03/src/P/EnergyGapLePerturbedNormSq_M87023.lean#L32-L40) account separately for the multiplicative and additive terms:

$$
\begin{aligned}
10(16\cdot10^7d)+2\cdot200+2&\le 2\cdot10^9d,\\
10(31\cdot10^{14}d)+200&\le 4\cdot10^{16}d.
\end{aligned}
$$

With these inequalities in hand, [the final case split](../deobfuscated/Arithmetic/project-03/src/P/EnergyGapLePerturbedNormSq_M87023.lean#L45-L50) closes the direct branch by monotonicity. In the specialized branch, the [transfer lemma](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L107-L108) combines the specialization-height bound, the estimate on $h(t)$, and the comparison with $h(P_j)$. Both branches give precisely the ceiling in Section 1.

### 4. Recover a one-variable function field from the plane equation

The geometric argument starts with $\Omega=k(x,y)$ and a nonzero relation $G(x,y)=0$. Since $x$ is transcendental over $k$, the element $y$ must be algebraic over $k(x)$: otherwise $x,y$ would be algebraically independent, contradicting the relation.

Because $y$ is a single algebraic generator, [the extension $\Omega/k(x)$ is finite](../deobfuscated/Arithmetic/project-03/src/P/GenusEqIffExistsDifferentialBasis_M59770.lean#L16-L32). Moreover, $k$ is algebraically closed, so every element of $\Omega$ algebraic over $k$ already belongs to $k$. Together these facts supply the function-field hypotheses needed to obtain a smooth model.

### 5. Transport the generators and identify the genera

The [comparison of divisor spaces](../deobfuscated/Arithmetic/project-03/src/P/GenusEqIffExistsDifferentialBasis_M59770.lean#L10-L14) first identifies the span defining $L(D)$ with the valuation subspace used in the geometric argument. The proof can therefore compare the same Riemann–Roch dimensions on both sides.

The [two directions of the correspondence](../deobfuscated/Arithmetic/project-03/src/P/GenusEqIffExistsDifferentialBasis_M59770.lean#L34-L55) now differ in what must be constructed:

- **From the function field to the curve:** obtain a smooth model and a $k$-isomorphism $k(C)\simeq\Omega$. Transport $x,y$ through its inverse, preserving transcendence, generation, and the polynomial relation. The genus comparison transfers $g\ge2$ to $g(C)\ge2$.
- **From the curve to the function field:** take $\Omega=k(C)$ itself. The regular-differential comparison supplies the eventual Riemann–Roch formula with $g=g(C)$, so the original generators already witness the arithmetic genus condition.

### 6. Discharge the geometric hypotheses and assemble the theorem

The correspondence initially takes a collection of geometric results as hypotheses. The [model-lifting construction](../deobfuscated/Arithmetic/project-03/src/P/DifferentialMembershipIff_M38697.lean#L181-L189) proves that collection, including the differential-membership criterion and the model-existence result used above. Substitution gives the [unconditional genus equivalence](../deobfuscated/Arithmetic/project-03/src/P/PlaneGenusIffIntermediateFieldEquation_M01366.lean#L11).

Finally, the [proved wrapper](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellProved.lean#L13-L23) identifies the arithmetic bound and geometric equivalence with the two conjuncts of `Statement`. Applying the equivalence to the smooth-model hypothesis yields `JointStatement`. **No auxiliary arithmetic or geometric hypothesis remains open.**

## 4. Verification & Reproducibility

| Project | Verified build target | Proved statements | Axiom receipt |
|---|---|---|---|
| `project-03` | [`Statements.EffectiveMordellProved`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellProved.lean#L1-L27) | [`Statement`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellProved.lean#L20-L21) · [`JointStatement`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellProved.lean#L23) | [Kernel axiom report](../receipts/axioms/project-03__EffectiveMordellProved.txt) |

The principal theorem `EffectiveMordellProof.statement_proved_2` and the smooth-model corollary `EffectiveMordellProof.row` depend only on `propext`, `Classical.choice`, and `Quot.sound`.

To reproduce the verified target from the `project-03` project root:

```bash
lake build Statements.EffectiveMordellProved
```
