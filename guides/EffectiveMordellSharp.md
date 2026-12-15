# Effective Mordell Sharp

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Projects: `project-03`, `project-06`

## 1. What the Theorem Asserts

Effective Mordell Sharp gives **four explicit bounds for the heights of points on algebraic curves**. Two exploit the geometry of particular curve families. The other two apply over arbitrary number fields and separate the contribution of the curve degree from that of the ground field.

The [formal statement](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L115-L122) groups these bounds into two conjuncts, `Special` and `AllDegrees`. Throughout, for a number field $F$ of degree $d=[F:\mathbb Q]$ and discriminant $\Delta_F$, the [absolute logarithmic height](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L10-L16) is

$$
h(x)=\frac{\operatorname{logHeight}_1(x)}{d}.
$$

### Special families (`Special`)

For a polynomial $Q$ over $F$, write $A(Q)=\sum_{\nu\in\operatorname{supp}Q}h(c_\nu)$, where $c_\nu$ are its coefficients. This is a **sum of individual coefficient heights**, as in the definitions of [`hP` and `hU`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L30-L38).

For every number field $F$, both families satisfy the following inequality, with $Q$, $D$ and $z$ specified below:

$$
h(z)\le
(15Dd)^{2\cdot 10^8d}\bigl(1+A(Q)+\log|\Delta_F|\bigr)
+(15Dd)^{4\cdot 10^{15}d}.
$$

- **[Smooth plane curves](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L79-L83).** Let $N\ge4$ and let $G\in F[X_0,X_1,X_2]$ be homogeneous of degree $N$. Assume that at every nonzero vector in $\overline F^3$, at least one partial derivative of $G$ is nonzero. For every $P\in F^3$ with $G(P)=0$ and every $i,j\in\{0,1,2\}$ with $P_i\ne0$, take $Q=G$, $D=N$ and $z=P_j/P_i$.
- **[Superelliptic curves](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L73-L77).** Let $N,m\in\mathbb N$ with $N\ge2$, and let $f\in F[X]$ be squarefree of degree $m$. Assume that some $a\in\mathbb N$ satisfies $a(N-1)\ge3$ and either $m=aN$ or $m+1=aN$. For every $s,t\in F$ with $s^N=f(t)$, take $Q=f$, $D=m+1$ and $z=t$.

The [geometric hypotheses](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L22-L26) are worth reading literally. In the plane case, the gradient condition is imposed on *all* nonzero vectors over the algebraic closure. In the superelliptic case, the conclusion bounds the base coordinate $t$, not the pair $(s,t)$.

### Arbitrary degrees (`AllDegrees`)

Let $\delta\in\mathbb N$, let $K$ be any number field of degree $d$, and fix an embedding $\iota:K\hookrightarrow\overline{\mathbb Q}$. Let $G\in K[X,Y]$ have total degree at most $\delta$. This time, $H\in\mathbb R$ bounds the height of **each** coefficient separately. Define the [field contribution](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L100-L101) by

$$
\Phi(K)=\frac{\log|\Delta_K|}{d}+(1+\log d)^{2^{55}}.
$$

Both estimates require $\iota G$ to be irreducible over $\overline{\mathbb Q}$ and to admit a field model $\Omega=\overline{\mathbb Q}(x,y)$ with $x$ transcendental over $\overline{\mathbb Q}$ and $(\iota G)(x,y)=0$.

The model's [places and genus](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L48-L56) are defined intrinsically. A place is a surjective discrete multiplicative valuation trivial on nonzero constants. For an integral divisor $D$, let $L(D)$ be the $\overline{\mathbb Q}$-span of the functions satisfying $v(f)\le\exp(D(v))$ at every place, where $\exp$ denotes the multiplicative encoding of an integer. The genus condition is the eventual Riemann–Roch equality: there exists $M\in\mathbb Z$ such that whenever $\deg D\ge M$,

$$
\dim_{\overline{\mathbb Q}}L(D)+g=\deg D+1.
$$

**[Mordell](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L103-L105).** If such a model exists with [genus $g\ge2$](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L64-L66), then every $P\in K^2$ with $G(P)=0$ satisfies, for each $j\in\{0,1\}$,

$$
h(P_j)\le\delta^{2^{420}}\bigl(H+\Phi(K)\bigr).
$$

**[Siegel](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L107-L111).** Let $g,n\in\mathbb N$. Suppose the model has genus $g$ and [exactly $n$ places](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean#L90-L93) at which $v(x)>1$ or $v(y)>1$, with $2g+n>2$. For every finite set $S$ of nonzero prime ideals of $\mathcal O_K$ and every $P\in K^2$ satisfying $G(P)=0$ and $v(P_j)\le1$ for both coordinates at every finite place $v\notin S$,

$$
h(P_j)\le\delta^{2^{420}}
\left(H+\frac1d\sum_{\mathfrak p\in S}\log\mathrm N\mathfrak p+\Phi(K)\right)
\qquad(j=0,1).
$$

Thus Siegel also covers genus one with at least one pole and genus zero with at least three distinct poles. A place where both coordinates have poles counts only once. In both estimates, the multiplier $\delta^{2^{420}}$ is independent of the field degree.

## 2. The Core Mathematical Strategy

Finiteness alone does not tell us how high a rational or integral point can lie. To obtain an effective bound, one needs an inequality that controls an unknown point using only the defining equation, the ground field and, for integral points, the allowed primes. The further difficulty here is to control how the constants change when the curve is put into a more convenient form.

### Special families: control the cost of changing coordinates

The first proof reduces the height problem to a weighted polynomial relation with auxiliary data $(G,\alpha,\beta,\lambda)$ and a solution $(s,t)$. The essential estimate is linear in the height of the specialized equation: the [polynomial size bound](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L38-L44) has the form

$$
h(t)\le D_0(Q_0+1)\,\mathcal H(G,\alpha,\beta,\lambda)+J_0,
$$

where $D_0$ is a polynomial degree bound, $\mathcal H$ is the specialization height, and $Q_0,J_0$ come from uniform parameter estimates. The distinction between the multiplicative and additive constants matters because they ultimately give the two different exponents in `Special`.

The advantage of the special families becomes clear from the [general plane-curve reduction](../deobfuscated/Arithmetic/project-03/src/P/EnergyGapLePerturbedNormSq_M87023.lean#L9-L33). There the auxiliary weight is $28\delta^9$ and the auxiliary degree satisfies $N\le\delta$, so the proof compares bases by

$$
15(28\delta^9)Nd\le(15\delta d)^{10}.
$$

Raising both sides to an exponent multiplies that exponent by ten on the right. The superelliptic presentation instead gives $aN\le m+1$, while the smooth-plane reduction controls the coordinate change by a sixth power of $15Nd$. Neither requires that tenth-power comparison.

### Arbitrary degrees: separate geometry from arithmetic

The second proof starts from a uniform coordinate estimate rather than trying to remove $d$ from the bounds for `Special`. For Mordell, the uniform estimate supplies the entire input to the polynomial-bound reduction. For Siegel, the proof also needs an intermediate-number-field criterion and a weighted-submodule estimate.

The crucial numerical step is to keep auxiliary degree factors separate from the arithmetic quantities they multiply. The [height comparison](../deobfuscated/Arithmetic/project-06/src/P/ArithmeticParameterEstimate_M49836.lean#L42-L44) illustrates the mechanism: for $c,y\ge1$ and $U\ge0$,

$$
T\le y(cU+2U),\qquad h\le c(U+T)
\quad\Longrightarrow\quad
h\le4c^2yU.
$$

The auxiliary height $T$ disappears, leaving a single factor multiplying $U$. Bounding that factor by a power of $\delta$ preserves linear dependence on the coefficient, prime and field contributions.

## 3. Step-by-Step Proof Spine

### A. From weighted equations to the special families

1. **Bound the auxiliary parameters.** The proof of [`curve_equation_bounds`](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L16-L36) computes the cardinalities of two auxiliary index sets as $5d+5$ and $2d+2$. These counts allow a finite-type estimate with size parameter $10d$, yielding the uniform bounds $J_0,Q_0$ needed for specialization.

2. **Pass from parameter sizes to point heights.** The lemma [`polynomial_size_bound_step`](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L38-L44) converts those bounds into the inequality for $h(t)$ above. The resulting [weighted criterion](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L83-L84) applies to solutions of the auxiliary equation. To return to the original coordinate, the [transfer lemma](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L107-L115) allows an overhead of $2k+2$ in the multiplicative exponent and $k$ in the additive exponent when the comparison uses a factor $X^k$.

3. **Use the superelliptic equation directly.** In [`superelliptic_bound`](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L117-L140), the degree condition supplies the weight $a$. Because $m=aN$ or $m+1=aN$, the weighted base $15aNd$ never exceeds $15(m+1)d$. The specialized coordinate is already the desired $t$.

4. **Recover every smooth-plane coordinate ratio.** The proof of [`smooth_plane_bound`](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L142-L171) sets $X=15Nd$ and establishes $100(N+1)^6\le X^6$. For each $P_j/P_i$, the [final case split](../deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L158-L171) gives either a direct bound or a specialized pair $(s,t)$. In the latter case, transfer with $k=6$ costs only $14$ and $6$ in the two exponents, respectively.

### B. From uniform coordinates to Mordell and Siegel

5. **Supply the arithmetic inputs.** For Mordell, [`mordell_theorem`](../deobfuscated/Arithmetic/project-06/src/P/MordellTheorem_M48073.lean#L4-L6) applies `mordell_of_polynomial_bound` to `uniform_coordinate_bound_holds`. For Siegel, [`exi_130`](../deobfuscated/Arithmetic/project-06/src/P/ExistsPolynomialRelationOnCone_M83497.lean#L6-L8) supplies that same bound together with `intermediate_number_field_criterion` and `weighted_polynomial_hom` to [`siegel_of_weighted_submodule`](../deobfuscated/Arithmetic/project-06/src/P/ArithmeticParameterEstimate_M49836.lean#L105-L106). All three inputs are proved results.

6. **Bound the auxiliary degree product.** Write $r$ for an auxiliary exponent, distinct from the curve genus. For $\delta\ge2$ and $N\le\delta$, [`scaled_degree_product_le_pow`](../deobfuscated/Arithmetic/project-06/src/P/ArithmeticParameterEstimate_M49836.lean#L15-L35) bounds $30(28\delta^9)N^2$ by $\delta^{21}$ and the auxiliary polynomial degree bound by $\delta^{41}$. If $B$ is at most the $r$-th power of that degree bound, then

   $$
   \bigl(30(28\delta^9)N^2\bigr)^{18}(B+1)
   \le\delta^{18\cdot21+1+41r}
   =\delta^{379+41r}.
   $$

7. **Close the Siegel exponent.** Taking $r=2^{406}$, the [exponent comparison](../deobfuscated/Arithmetic/project-06/src/P/ArithmeticParameterEstimate_M49836.lean#L37-L40) absorbs the remaining factors because

   $$
   2+5\cdot200+5\cdot200+379+41\cdot2^{406}\le2^{420}.
   $$

   The [closing calculation](../deobfuscated/Arithmetic/project-06/src/P/ArithmeticParameterEstimate_M49836.lean#L172-L183) passes this inequality, the degree-product bound and the height estimates to [`arithmetic_parameter_estimate`](../deobfuscated/Arithmetic/project-06/src/P/ArithmeticParameterEstimate_M49836.lean#L51-L52). This yields the stated multiplier without introducing a field-dependent exponent.

## 4. Verification & Reproducibility

The two verified targets prove complementary halves of `EffectiveMordellSharp.Statement`. In each project, `sta_101` identifies the public conjunct with its internal formulation by definitional equality. The final theorem then pairs the two corresponding proofs.

| Project | Proved target | Conclusion | Axiom receipt |
|---|---|---|---|
| `project-03` | [`Statements.EffectiveMordellSharpProvedA`](../deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharpProvedA.lean#L18-L20) | `Special` — smooth plane and superelliptic | [Receipt A](../receipts/axioms/project-03__EffectiveMordellSharpProvedA.txt) |
| `project-06` | [`Statements.EffectiveMordellSharpProvedB`](../deobfuscated/Arithmetic/project-06/src/Statements/EffectiveMordellSharpProvedB.lean#L19-L21) | `AllDegrees` — Mordell and Siegel | [Receipt B](../receipts/axioms/project-06__EffectiveMordellSharpProvedB.txt) |

Run each command from its corresponding project root:

```bash
# project-03
lake build Statements.EffectiveMordellSharpProvedA

# project-06
lake build Statements.EffectiveMordellSharpProvedB
```

Both `EffectiveMordellSharpProofA.statement_proved_2` and `EffectiveMordellSharpProofB.statement_proved_2` are closed theorems. **No open hypotheses remain.** Their axiom receipts list only `propext`, `Classical.choice` and `Quot.sound`.
