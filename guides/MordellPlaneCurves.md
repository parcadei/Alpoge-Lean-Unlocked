# Mordell Plane Curves

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project: `project-11`

## 1. What the Theorem Asserts

The classical Mordell conjecture gives finiteness of rational points on a curve of genus at least two over a number field. Finiteness alone, however, gives no numerical bound on the heights of those points. This theorem supplies an **explicit, uniform bound on both coordinate heights** for an affine plane model, using only the degree and coefficient heights of its equation and the degree and discriminant of the ground field.

Let $K$ be any number field, write $d=[K:\mathbb Q]$ and $\Delta_K=\operatorname{disc}(K)$, and fix an embedding $i:K\hookrightarrow\overline{\mathbb Q}$. For $z\in K$, use the [absolute logarithmic height](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurves.lean#L12-L20)

$$
h(z)=\frac{\operatorname{logHeight}_1(z)}{d}.
$$

For every $\delta\in\mathbb N$, every $\eta\in\mathbb R$, and every polynomial $G=\sum_{a,b}c_{ab}X^aY^b\in K[X,Y]$, suppose that:

- $\deg_{\mathrm{tot}}G\le\delta$ and $h(c_{ab})\le\eta$ for every $(a,b)\in\mathbb N^2$;
- the polynomial $G_i$ obtained by applying $i$ to the coefficients is irreducible over $\overline{\mathbb Q}$;
- the function field of $G_i=0$ has genus at least two, in the precise sense below.

Then **every** $(x,y)\in K^2$ satisfying $G(x,y)=0$ obeys

$$
\begin{aligned}
\max\{h(x),h(y)\}
&\le (15\delta d)^{2\cdot10^9 d}
       \bigl(1+\eta+\log|\Delta_K|\bigr)\\
&\quad +(15\delta d)^{4\cdot10^{16}d}.
\end{aligned}
$$

In particular, for fixed $\delta$ and $d$, the bound is affine in $\eta$ and $\log|\Delta_K|$. It requires neither a smooth plane equation nor a separate nonsingularity assumption on the point.

### The geometric hypothesis

The formalization measures genus on the function field rather than by the degree of the plane equation. This distinction matters because singularities can lower the geometric genus of a plane curve.

Write $k=\overline{\mathbb Q}$. The [geometric predicate `HasLargeHeight`](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurves.lean#L45-L47) requires irreducibility of $G_i$ and the existence of a field extension $\Omega/k$, elements $u,v\in\Omega$, and an integer $g\in\mathbb N$ with $g\ge2$ such that

$$
u\text{ is transcendental over }k,\qquad
\Omega=k(u,v),\qquad G_i(u,v)=0,
$$

and $\Omega$ satisfies the following [eventual Riemann–Roch identity](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurves.lean#L32-L41).

A place $w$ is a surjective valuation on $\Omega$ with value group $\mathbb Z$ written multiplicatively, with zero adjoined, and trivial on $k^\times$. For a finitely supported divisor $D=\sum_w D(w)[w]$ with integer coefficients, put $\deg D=\sum_w D(w)$ and

$$
\ell(D)=\dim_k\operatorname{span}_k
\{f\in\Omega:\ w(f)\le\exp(D(w))\text{ for every place }w\}.
$$

Here $\exp(n)$ denotes the multiplicative representative of the integer $n$ in the valuation group. The genus condition is that there exists $N_0\in\mathbb Z$ such that **every** divisor $D$ of degree at least $N_0$ satisfies

$$
\ell(D)+g=\deg D+1.
$$

Thus, despite its name, `HasLargeHeight` imposes no lower bound on the height of a rational point. It packages the geometry needed for the [height inequality](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurves.lean#L53-L65), which is exactly the public proposition [`MordellPlaneCurves.Statement`](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurves.lean#L67-L68).

## 2. The Core Mathematical Strategy

The obstacle to an explicit Mordell bound is not merely proving that sufficiently large points cannot occur. One must specify **how large is too large** without leaving an unknown constant attached to the individual curve. Even a reduction to another equation would fall short if its coefficients or the cost of recovering the original coordinates were uncontrolled.

The proof therefore constructs an [arithmetic alternative](../deobfuscated/Arithmetic/project-11/src/P/EnergyGapLePerturbedNormSq_M00823.lean#L20-L29) that controls both the auxiliary equation and the passage back to the original point. For a solution $P=(x,y)$ and either coordinate $P_j$, there are two possibilities:

- **Direct bound.** The height of $P_j$ is already controlled by an estimate with factor $(\delta d+2)^{200}$.
- **Auxiliary equation.** There is a pair $(s,t)$ satisfying an auxiliary relation, together with an inequality controlling $h(P_j)$ through $h(t)$ with factor $(\delta+2)^6$.

The second possibility is useful because the auxiliary data come with their own height estimate and an integer parameter $2\le N\le\delta$. A weighted-polynomial estimate then controls the auxiliary solution at the scale

$$
Y=15(28\delta^9)Nd.
$$

The decisive observation is that this apparently larger scale is bounded by the tenth power of the scale in the theorem:

$$
Y\le420\delta^{10}d\le(15\delta d)^{10}.
$$

Consequently, passing to the auxiliary equation costs a factor of at most ten in the relevant exponents. The remaining costs come from bounding the auxiliary data and recovering the original coordinate. The proof accounts for both explicitly, so neither branch leaves an auxiliary parameter or an unproved arithmetic hypothesis in the conclusion.

## 3. Step-by-Step Proof Spine

### 1. Construct the arithmetic alternative

The [construction of the bivariate height alternative](../deobfuscated/Arithmetic/project-11/src/P/EnergyGapLePerturbedNormSq_M00823.lean#L20-L23) brings together three kinds of arithmetic input:

- **Local and global heights:** placewise absolute-value bounds, together with height comparisons through extensions and intermediate fields.
- **Integral presentations:** an integrality criterion, cleared numerators, and the existence of a denominator for a polynomial relation.
- **Specialization:** prime-ideal approximation and the alternative between a height bound and a specialized root.

These inputs yield `number_field_extension_condition_holds_10`, whose conclusion is `bivariate_point_height_alternative`. In particular, the specialization alternative is supplied by a proved result, not assumed as an additional conjecture.

### 2. Obtain an estimate applicable to every auxiliary solution

The [single-coordinate proof](../deobfuscated/Arithmetic/project-11/src/P/EnergyGapLePerturbedNormSq_M00823.lean#L25-L34) extracts an integer $N\le\delta$, an auxiliary polynomial $G'$, parameters $\alpha,\beta,\lambda$, structural conditions `hD`, and a height estimate `hS` for the auxiliary data. The structural conditions also give $N\ge2$.

Those same conditions allow the proof to apply `weighted_polynomial_hom` with parameters $28\delta^9$, $N$, and $d$. The resulting estimate `hT` applies to any pair $(s,t)$ satisfying the auxiliary relation. Its two powers of $Y$ have exponents

$$
e=16\cdot10^7d,\qquad f=31\cdot10^{14}d.
$$

The order matters: the proof obtains this estimate *before* choosing which branch holds for $P_j$. Thus, whenever specialization produces a pair $(s,t)$, its defining relation is exactly the input needed to invoke `hT`.

### 3. Express every growth factor in a common base

Set $X=15\delta d$. Since $d\ge1$ and $2\le N\le\delta$, one has $X\ge2$. Nonnegativity of heights and the coefficient hypothesis give $\eta\ge0$, while the discriminant estimate gives $\log|\Delta_K|\ge0$.

These facts justify the [three base comparisons](../deobfuscated/Arithmetic/project-11/src/P/EnergyGapLePerturbedNormSq_M00823.lean#L30-L49):

$$
(\delta d+2)^{200}\le X^{200},\qquad
(\delta+2)^6\le X^{200},\qquad
Y\le X^{10}.
$$

The last comparison uses $N\le\delta$ to eliminate the only remaining auxiliary degree parameter. It gives $Y^e\le X^{10e}$ and $Y^f\le X^{10f}$, so the proof can now compare exponents rather than entire height expressions.

### 4. Account for the two final exponents

The [exponent comparisons](../deobfuscated/Arithmetic/project-11/src/P/EnergyGapLePerturbedNormSq_M00823.lean#L50-L58) are explicit integer inequalities:

$$
\begin{aligned}
10e+2\cdot200+2
&=1\,600\,000\,000d+402
 \le 2\cdot10^9d,\\
10f+200
&=31\cdot10^{15}d+200
 \le 4\cdot10^{16}d.
\end{aligned}
$$

The first comparison allows for two factors bounded by $X^{200}$ and a further $X^2$ in the transfer estimate. The second allows for one factor bounded by $X^{200}$. These separate allowances explain why the coefficient-dependent term and the additive term in the theorem have different exponents.

### 5. Close both branches and recover the maximum

The proof now [applies the alternative to $P$ and $j$](../deobfuscated/Arithmetic/project-11/src/P/EnergyGapLePerturbedNormSq_M00823.lean#L59-L69). In the direct branch, it enlarges $X^{200}$ to $X^{2\cdot10^9d}$ and adds the nonnegative term $X^{4\cdot10^{16}d}$.

In the auxiliary branch, the transfer lemma combines three inequalities: the estimate `hS` on the auxiliary data, the estimate `hT s t hst` on the specialized solution, and the comparison between the original coordinate and $t$. The base and exponent comparisons from Steps 3–4 put their combination under exactly the same bound as in the direct branch.

Because the resulting inequality holds for either index $j\in\operatorname{Fin}2$, the [internal theorem `Statement_5`](../deobfuscated/Arithmetic/project-11/src/P/Statement_M09518.lean#L6-L14) applies it at $0$ and $1$ to obtain the bound on $\max\{h(x),h(y)\}$.

Finally, the [proved wrapper](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurvesProved.lean#L4-L17) checks by reflexivity that the five public definitions agree with their internal counterparts and that the public proposition is the type of the internal theorem. It therefore exports the proof directly, with **no open hypotheses beyond the stated assumptions on the field, equation, and point**.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-11` | [`Statements.MordellPlaneCurvesProved`](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurvesProved.lean#L1-L17) | [Verified axioms](../receipts/axioms/project-11__MordellPlaneCurvesProved.txt) |

The receipt confirms that each of the following declarations depends only on `propext`, `Classical.choice`, and `Quot.sound`:

- [`MordellPlaneCurvesProof.definitions_eq_2`](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurvesProved.lean#L4-L10) — agreement of the five foundational definitions.
- [`MordellPlaneCurvesProof.sta_101`](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurvesProved.lean#L12-L14) — agreement of the public proposition and the internal theorem type.
- [`MordellPlaneCurvesProof.statement_proved_2`](../deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurvesProved.lean#L16-L17) — proof of the public height bound.

To rebuild the verified target from the `project-11` project root, run:

```bash
lake build Statements.MordellPlaneCurvesProved
```
