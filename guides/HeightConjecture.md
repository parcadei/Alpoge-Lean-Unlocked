# Height Conjecture

> **Verification status:** Lean `v4.34.1` (Mathlib `d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project `project-03`

## 1. What the Theorem Asserts

The stable height of an abelian variety of dimension $g$ is bounded above by a linear function of its bad-reduction primes and the discriminant of its ground field. The leading coefficient can be taken arbitrarily close to $g/2$ from above. **No coefficient strictly below $g/2$ works, even over a fixed number field.**

### The arithmetic bound

Let $K\subseteq\overline{\mathbb Q}$ be a number field of degree $d=[K:\mathbb Q]$, let $A/K$ be an abelian variety of dimension $g$, and let $S$ be any finite set of nonzero prime ideals of $\mathcal O_K$ outside which $A$ has good reduction.

The formalization [defines good reduction through inertia](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L116-L124): at a prime $w$, every inertia element fixing $K$ must fix every geometric torsion point annihilated by an integer prime to the residue characteristic.

Write $Nw=|\mathcal O_K/w|$ and put

$$
D(K,S)=\frac{\displaystyle\sum_{w\in S}\log Nw+\log|\operatorname{disc}K|}{d}.
$$

Each prime in $S$ contributes **once**, without a conductor exponent. For every $n\in\mathbb N$ and every regular top-form model $m$ of $A$, the [verified upper bound](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L217-L223) is

$$
\boxed{
h_{\mathrm{st}}(m)\le
\left(\frac g2+\frac1{n+1}\right)D(K,S)
+\operatorname{ack}(28,g+n+d+5).
}
$$

Here $\operatorname{ack}$ is Lean's Ackermann function. The additive constant depends only on $g,n,d$, not on $A$, $S$, or the chosen model. Increasing $n$ improves the slope at the expense of this constant; the theorem does **not** assert an upper bound with slope exactly $g/2$.

Conversely, [sharpness](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L294-L297) says that for **every** such $K$, every positive integer $g$, and every $a,C\in\mathbb R$ with $a<g/2$, there exist $A/K$ of dimension $g$, a finite $S$ outside which $A$ has good reduction, and a regular $m$ such that

$$
h_{\mathrm{st}}(m)>aD(K,S)+C.
$$

### What height is being bounded?

A [top-form model](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L17-L35) consists of a finitely generated $K$-subalgebra $R\subseteq K(A)$ with fraction field $K(A)$, a transcendence basis $t_1,\ldots,t_g\in R$, and a nonzero $f\in R$. These data represent the rational differential

$$
\omega_m=f\,dt_1\wedge\cdots\wedge dt_g.
$$

For each embedding $s:K\hookrightarrow\mathbb C$, the squared archimedean norm is defined by integrating over the coordinate space and summing over the points above each coordinate tuple:

$$
M_s(m)=\int_{\mathbb C^g}
\sum_{\substack{\varphi:R\to\mathbb C\\
\varphi|_K=s,\ \varphi(t_i)=z_i}}
|\varphi(f)|^2\,dz.
$$

The model is **regular** precisely when $0<M_s(m)<\infty$ for every $s$.

At the finite places, pass to a number field extension $L/K$ and a [compatible compositum](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L130-L134) $E=L K(A)$: the embeddings agree on $K$, preserve linear independence under scalar extension, and generate $E$.

The [smooth multipliers](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L153-L162) are the scalars $c\in L$ for which $c\omega_m$ is regular at every valuation ring of $E$ essentially of finite type and formally smooth over $\mathcal O_L$. Regularity there means expressibility as a finite sum of forms $a\,du_1\wedge\cdots\wedge du_g$ with all coefficients and functions in the ring.

When the multiplier set is a nonzero fractional ideal $I$ of $\mathcal O_L$, its [normalized arithmetic degree](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L196-L199) is

$$
\delta_m(I)=
-\frac{\log N(I)}{[L:\mathbb Q]}
-\frac{1}{2d}\sum_{s:K\hookrightarrow\mathbb C}\log M_s(m).
$$

The two denominators matter: the ideal norm is normalized over $L$, while the archimedean contribution is averaged over the original field $K$.

A real number $H$ belongs to [the set of admissible bounds](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L279-L282) if there exists a finite extension $L_1/K$ such that, [for every further number field extension and compatible compositum](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L201-L205), the smooth multipliers form a nonzero fractional ideal $I$ with $\delta_m(I)\le H$. The stable height is

$$
h_{\mathrm{st}}(m)=\inf\operatorname{bounds}(m).
$$

### The five conclusions

The full [statement](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L303-L308) proves more than the numerical inequality.

| Lean predicate | Mathematical conclusion |
|---|---|
| [`StableHeightWith`](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L291-L292) | The infimum is a genuine greatest lower bound, and the boxed inequality holds. |
| [`StableNeronHeightWith`](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L225-L230) | After a finite extension, the same bound holds over every further compatible extension for the multiplier degree of every Néron or proper smooth model. |
| [`DegreeIsStable`](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L284-L289) | Over any compatible number field extension admitting a smooth model $\mathcal G$ with semiabelian reduction, the multiplier degree on $\mathcal G$ or any Néron model is at most $H$ if and only if $h_{\mathrm{st}}(m)\le H$. |
| [`SlopeSharp`](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L294-L297) | Every smaller slope fails for every additive constant, even with $K$ and $g>0$ fixed. |
| [`AllVarietiesOccurInFamilies`](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean#L232-L237) | Every $A/K$ has good reduction outside some finite $S$ and admits a regular $m$; another top-form model is regular exactly when its form is a $K$-scalar multiple of $\omega_m$. |

## 2. The Core Mathematical Strategy

The difficulty is to reconcile two descriptions of height. The first tests a differential at **all smooth valuation rings over all sufficiently large extensions**. The second computes one fractional ideal on **a single geometric model**. An upper estimate alone cannot establish that these descriptions agree, or even that the eventual bounds are bounded below.

The proof separates three issues.

**From differential forms to ideals.** A transcendence basis supplies a basis of Kähler differentials, so the space of differentials has dimension $g$ and its top exterior power is one-dimensional. The proof then organizes the smooth multipliers into an $\mathcal O_L$-submodule of $L$. Valuation and ideal estimates allow this submodule to be compared with the scalars making the form regular in every local ring of the chosen model.

**From ideals to an exact height.** Once the comparison holds for every threshold $H$, one successful upper estimate supplies a nonzero fractional ideal $I$. Its underlying set determines it uniquely, so every subsequent threshold tests the *same* number $\delta_m(I)$. The admissible thresholds therefore form the closed ray $[\delta_m(I),\infty)$, whose infimum is its left endpoint.

**From individual models to a uniform inequality.** Additive lattices, ideal norms, class-group bounds, and uniform affine relations supply the explicit upper estimate. A separate descent argument supplies a lower bound across extensions. Together these prove that the infimum is genuine without requiring a semiabelian model as an input to the numerical theorem. The sharpness argument additionally uses the arithmetic of multiplication on Weierstrass curves.

## 3. Step-by-Step Proof Spine

### 1. Descend local valuation data

The [valuation-descent theorem](../deobfuscated/Arithmetic/project-03/src/P/ExistsBihomogeneousCoordinates_M67914.lean#L48-L57) combines ramification and valuation-extension results with integrality, polynomial elimination, bounded polynomial configurations, and local-model estimates.

Its conclusion is a conjunction: `height_conjecture ∧ exists_unique_group_law`. The first projection, `height_conjecture_holds`, supplies the geometric input for comparing model degrees with eventual bounds. The second establishes existence and uniqueness of the group law.

### 2. Compare smooth places with local rings on a model

The [model-height comparison](../deobfuscated/Arithmetic/project-03/src/P/ModelHeightEstimate_M35971.lean#L8-L37) first constructs a differential basis from the transcendence basis and computes its rank. That rank is needed to transfer regularity from smooth valuation rings to the local rings of the model.

The proof explicitly checks that smooth multipliers contain zero and are closed under addition and multiplication by $\mathcal O_L$. It then uses nontriviality and Dedekind-domain estimates to obtain an equivalence, for every $H$, between the model's multiplier-degree condition and the affine height bound.

### 3. Transport the comparison through extensions and identify the endpoint

To apply this equivalence after base change, the proof [constructs a model over the larger field](../deobfuscated/Arithmetic/project-03/src/P/ModelHeightEstimate_M35971.lean#L39-L77) with the transported coefficient and coordinates. Its archimedean contribution at an embedding $s:L\hookrightarrow\mathbb C$ equals the original contribution at $s|_K$. Averaging over embeddings therefore preserves the normalized archimedean term.

A common number field extension reconciles the two eventuality conditions. With that comparison in place, the [closed-ray argument](../deobfuscated/Arithmetic/project-03/src/P/ModelHeightEstimate_M35971.lean#L78-L84) invokes the arithmetic bound at $n=0$ to obtain one ideal $I$. Equality of the underlying multiplier sets forces every witness to equal $I$, so the proof can take the infimum explicitly using `csInf_Ici`.

This yields [`affine_height_conjecture_holds`](../deobfuscated/Arithmetic/project-03/src/P/ExistsBihomogeneousCoordinates_M67914.lean#L55-L59), the model-stability input to the final theorem.

### 4. Prove the uniform estimate and bound the infimum from below

The [valuation results](../deobfuscated/Arithmetic/project-03/src/P/IndicatorPairDecomposition_M71979.lean#L87-L114) establish restriction to intermediate fields, integral presentations for lifted bases, and integrality criteria for dual tangent families. In particular, valuation restriction and the valued-subfield condition enter the arithmetic specialization used in field descent.

The [quantitative argument](../deobfuscated/Arithmetic/project-03/src/P/ArithmeticBoundConditionAckermann_M34430.lean#L16-L19) combines lattice and ideal estimates with uniform affine relations, logarithmic thresholds, and a matrix-bound comparison against $\operatorname{ack}(28,g+n+d+5)$.

From this estimate, the [arithmetic assembly](../deobfuscated/Arithmetic/project-03/src/P/ArithmeticBoundConditionAckermann_M34430.lean#L21-L34) derives uniform model-degree and height bounds. It also proves `height_bound_conjecture_holds`, supplying the finite exceptional set and regular models, and `field_descent`, supplying the lower bound.

The [greatest-lower-bound argument](../deobfuscated/Arithmetic/project-03/src/P/ModelHeightEstimate_M35971.lean#L86-L89) now has exactly its two required inputs: the explicit estimate makes the set nonempty, and descent makes it bounded below. Its infimum is therefore a lower bound for every admissible threshold, including the explicit one.

### 5. Supply the multiplication formulas needed for sharpness

For a nonsingular affine point $P=(x,y)$ on a Weierstrass curve, the [division-sequence condition](../deobfuscated/Arithmetic/project-03/src/P/WeierstrassCurveConditionHolds_M69214.lean#L17-L19) relates the group law to a sequence $w:\mathbb Z\to K$:

$$
[n]P=0\iff w(n)=0,\qquad
x([n]P)=x-\frac{w(n+1)w(n-1)}{w(n)^2}
\quad\text{if }w(n)\ne0.
$$

Thus the same sequence detects torsion and computes the coordinates of nonzero multiples. The proof uses a [symmetric addition formula](../deobfuscated/Arithmetic/project-03/src/P/WeierstrassCurveConditionHolds_M69214.lean#L21-L35) for $x(P+Q)+x(P-Q)$ and [identifies the resulting expressions with evaluated division polynomials](../deobfuscated/Arithmetic/project-03/src/P/WeierstrassCurveConditionHolds_M69214.lean#L515-L528).

The [group-height argument](../deobfuscated/Arithmetic/project-03/src/P/ExistsBihomogeneousCoordinates_M67914.lean#L61-L65) combines this identity with Weierstrass reduction, integrality, extension properties, the arithmetic bound, and field descent. Its conclusion, `group_height_conjecture_holds`, supplies the sharpness component.

### 6. Assemble the unconditional theorem

The [proved wrapper](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjectureProved.lean#L5-L8) applies `HeightConjecture_1.iff.2` to the five established results: `ackermann_dedekind_bound`, `uniform_degree_condition_ackermann`, `affine_height_conjecture_holds`, `group_height_conjecture_holds`, and `height_bound_conjecture_holds`.

These discharge all five conjuncts of `HeightConjecture.Statement`. **No open hypotheses remain.**

## 4. Verification & Reproducibility

| Project | Proved target | Axiom receipt |
|---|---|---|
| `project-03` | [`Statements.HeightConjectureProved`](../deobfuscated/Arithmetic/project-03/src/Statements/HeightConjectureProved.lean#L1-L8) | [Verified dependencies](../receipts/axioms/project-03__HeightConjectureProved.txt) |

The theorem `HeightConjectureProof.statement_proved_2` depends only on `propext`, `Classical.choice`, and `Quot.sound`.

From the `project-03` root, rebuild the verified target with:

```bash
lake build Statements.HeightConjectureProved
```
