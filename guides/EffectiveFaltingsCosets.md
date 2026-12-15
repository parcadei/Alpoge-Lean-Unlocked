# Effective Faltings Cosets

> **Verification status:** Lean `v4.34.1` (`Mathlib d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project `project-05`

## 1. What the Theorem Asserts

A height bound away from exceptional cosets leaves a geometric question unanswered: **how complicated can the exceptional cosets themselves be?** Effective Faltings Cosets gives explicit bounds on both sides. Either a point has bounded logarithmic height, or it lies on a translate of an infinite subgroup for which both the subgroup and the translate admit equations of bounded degree.

### The geometric and arithmetic data

Fix a number field $\mathbb Q\subseteq F\subseteq\overline{\mathbb Q}$, and write $d=[F:\mathbb Q]$ and $\Delta_F=\operatorname{disc}(F)$. Let $A$ be an [abelian variety over $F$](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L14-L20), formalized as a proper, geometrically integral group scheme. Choose an [affine cover with coordinate ratios](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L38-L44) giving $r+1$ projective coordinates.

For arbitrary $g,r,m,n\in\mathbb N$, take a subset $X$ of the underlying space of $A$ and the following polynomial data over $F$:

- **Defining equations:** $m$ homogeneous polynomials $\sigma_i$ in $r+1$ variables. A nonzero vector in $\overline{\mathbb Q}^{r+1}$ annihilates every $\sigma_i$ if and only if it represents a geometric point of $A$ lying in $X$.
- **Difference laws:** $n$ tuples $(\mathrm{law}_{j\ell})_{\ell=0}^{r}$ of polynomials in two blocks of $r+1$ variables, satisfying the [projective law condition on $X$](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L293-L298) for the operation $(P,Q)\mapsto PQ^{-1}$.

Assume $m+n+r\le g$ and that every $\sigma_i$ and every $\mathrm{law}_{j\ell}$ has total degree at most $g$. Thus $g$ measures the complexity of the presentation, not merely the dimension of $A$.

For a polynomial $p$, its [coefficient height](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L270-L271) is the **sum** of the logarithmic heights of its nonzero coefficients. Put

$$
h_{\mathrm{coeff}}(p)=
\sum_{\alpha\in\operatorname{supp}(p)}
\operatorname{logHeight}_1(p_\alpha),
\qquad
C=\sum_i h_{\mathrm{coeff}}(\sigma_i)
+\sum_j\sum_{\ell=0}^{r}h_{\mathrm{coeff}}(\mathrm{law}_{j\ell}).
$$

### The degree-bounded dichotomy

For **every** $P\in A(\overline{\mathbb Q})$ lying in $X$ and **every** $z\in F^{r+1}$ representing $P$ in the chosen coordinates, [the proved dichotomy](../deobfuscated/Arithmetic/project-05/src/P/AckermannFaltingsBounds_M74223.lean#L13-L24) gives at least one of the following alternatives.

**1. A coset of bounded defining degree.** There exists an infinite subgroup $H\le A(\overline{\mathbb Q})$ such that $PH\subseteq X$, and both $H$ and $PH$ are cut out by homogeneous polynomials over $\overline{\mathbb Q}$ of total degree at most

$$
e(g)=(g+2)^{2(g+2)^2}.
$$

Here [cut out](../deobfuscated/Arithmetic/project-05/src/P/AckermannFaltingsBounds_M74223.lean#L8-L11) means equality of point sets: for each $S\in\{H,PH\}$ there is a family $(\tau_i)$ such that, for every nonzero $y\in\overline{\mathbb Q}^{r+1}$,

$$
\bigl(\forall i,\ \tau_i(y)=0\bigr)
\quad\Longleftrightarrow\quad
y\text{ represents a point of }S.
$$

The bound controls the degrees of the equations, not their coefficient heights or their field of definition beyond $\overline{\mathbb Q}$.

**2. An explicit height bound.** The projective logarithmic height of $z$ satisfies

$$
\operatorname{logHeight}(z)
\le
\operatorname{ack}(17,g+5)\,C
+\operatorname{ack}(17,g+d+5)
\bigl(1+\log|\Delta_F|\bigr).
$$

The [two bounds](../deobfuscated/Arithmetic/project-05/src/P/AckermannFaltingsBounds_M74223.lean#L95-L97) have markedly different dependencies. The defining degree depends only on $g$, whereas the height ceiling also accounts for the coefficients, the field degree and the discriminant.

### The companion bounds

The full theorem combines the degree-bounded conclusion with two further groups of results:

- **An explicit Vojta constant:** computability and Ackermann majorants $\operatorname{ack}(12+j,b+5)$ for its iterated jumps, existence of addition laws, and bounds obtained by four further jumps for [uniform logarithmic cotangent data](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L273-L283), five for the [abelian off-coset bound](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L299-L309), and six for the [coset-list bound](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L248-L260).
- **Ackermann specializations:** level **17** for the abelian off-coset bound and level **18** for the coset-list extension-degree and logarithmic-height bounds.

## 2. The Core Mathematical Strategy

The obstruction to a global height bound is geometric. If $X$ contains a positive-dimensional subgroup translate, rational points on that translate can have unbounded height. But merely finding an infinite subgroup $H$ with $PH\subseteq X$ does not give equations for $H$. Indeed, an arbitrary infinite subgroup need not even be Zariski closed.

The proof therefore separates two tasks: **bound the height off all infinite cosets, then replace any exceptional subgroup by one whose equations can be controlled.**

### Arithmetic: from explicit constants to Ackermann bounds

The arithmetic argument organizes its growth estimates around a single [iteration operator](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L65). For $G:\mathbb N\to\mathbb N$, write $G^{\circ s}$ for $s$-fold composition. Then

$$
J(G)(b)=G^{\circ(G^{\circ99}(b))}(b).
$$

The number of iterations is itself obtained by iterating $G$. The starting function is equally explicit: for a bound $B$ and a block-size function $s$, the [base and Vojta bounds](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L373-L376) are

$$
B_0(k)=(k+2)^{k+2}
+\sum_{j=0}^{k}\bigl(B(s(j))+1\bigr)\bigl(s(j)+1\bigr),
\qquad
\operatorname{vojtaBound}(B,s)=J^{\circ7}(B_0).
$$

The [block size](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L361-L367) combines primitive-element, norm-form and relative bounds. The [derivative constant](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean#L341-L355) incorporates the comparison and auxiliary constants, including the double exponential $2^{2^{100000m+100000}}$.

These growth functions acquire arithmetic content through polynomial derivation ranks, elimination polynomials and bounds for number-field extensions. The coset-list argument additionally controls valuations, places and specialization. The two arguments use different rank majorants, yielding the respective Ackermann levels 17 and 18.

### Geometry: replace the subgroup, then separate points

The key geometric move is to **enlarge** the original subgroup. Starting with $PH\subseteq X$, the proof constructs a stabilizer subgroup $H'\supseteq H$ for which $PH'\subseteq X$ still holds. The inclusion preserves infinitude, while the stabilizer conditions make polynomial separation possible.

A separator for a set $S$ is a polynomial vanishing on every representative of $S$ but not at a specified exterior vector. Why are ordinary polynomials enough when the conclusion requires homogeneous equations? Write a separator as $p=\sum_i p_i$ in homogeneous components. For every representative $z$ of $S$ and every nonzero scalar $t$,

$$
0=p(tz)=\sum_i t^i p_i(z).
$$

Because the field is infinite, every coefficient $p_i(z)$ vanishes. Yet at least one component remains nonzero at the exterior vector. Thus separation gives homogeneous defining equations without increasing the degree.

To pass from $H'$ to $PH'$, the proof uses the identity

$$
PH'=\{Q\in X:QP^{-1}\in H'\}.
$$

Substituting the coordinate laws for $Q\mapsto QP^{-1}$ into a degree-$e$ separator costs at most a factor of $g$. This is why the proof can bound the equations of the translate as well as those of the subgroup.

## 3. Step-by-Step Proof Spine

1. **Establish the arithmetic dichotomy before asking for equations.**  
   The [level-17 theorem](../deobfuscated/Arithmetic/project-05/src/P/EffectiveFaltingsBoundAckermann_M88574.lean#L8-L10), `effective_faltings_bound_ackermann`, combines abelian coordinate compatibility with a polynomial derivation-rank argument using factorization, elimination and polynomial identities. The rank estimate `theta_locus_ackermann 4 17` and the number-field extension estimates supply the explicit height coefficients. The remaining alternative gives an infinite subgroup, but not yet bounded-degree equations.

2. **Prove the stronger arithmetic estimates needed for coset lists.**  
   The [level-18 theorem](../deobfuscated/Arithmetic/project-05/src/P/EffectiveFaltingsBoundAckermann_M88574.lean#L18-L23), `ackermann_growth_certificate`, uses `theta_locus_ackermann 5 18` together with prime-power windows, local valuation estimates, place bounds and number-field specialization. This is a companion argument for extension degrees and heights, not an extra hypothesis of the level-17 dichotomy.

3. **Put the geometric points into a common projective framework.**  
   The [coordinate interface](../deobfuscated/Arithmetic/project-05/src/P/FilteredPieceLeHomogeneousImage_M89341.lean#L8-L13), `HomogeneousVanishingPoint`, requires nonzero representatives, invariance under nonzero scaling, proportionality of representatives of the same point, uniqueness of the point represented by a vector, and coverage. The [smooth-coordinate construction](../deobfuscated/Arithmetic/project-05/src/P/AckermannFaltingsBounds_M74223.lean#L26-L41) verifies these properties for the polynomial group functor’s Witt-coordinate lifts. This supplies exactly the projective invariance needed for homogeneous separation.

4. **Control the degree under inverse images.**  
   The [separation predicate](../deobfuscated/Arithmetic/project-05/src/P/FilteredPieceLeHomogeneousImage_M89341.lean#L18-L20), `dis_100`, tests every exterior nonzero vector. The [pullback lemma](../deobfuscated/Arithmetic/project-05/src/P/FilteredPieceLeHomogeneousImage_M89341.lean#L30-L44) turns degree-$e$ separation of a nonempty set $S$, with $e>0$, into degree-$eg$ separation of $\{Q\in V:\varphi(Q)\in S\}$. Outside $V$, a defining equation already separates the vector; inside $V$, a compatible coordinate tuple allows substitution into a separator for $S$.

5. **Construct the enlarged subgroup and recover its translate.**  
   The [stabilizer argument](../deobfuscated/Arithmetic/project-05/src/P/FilteredPieceLeHomogeneousImage_M89341.lean#L108-L156), `homogeneous_vanishing_degree_bound_1`, produces $H'\supseteq H$, proves $PH'\subseteq X$ and obtains separators for $H'$. It then rewrites $PH'$ as the inverse image under $Q\mapsto QP^{-1}$ inside $X$, so the preceding pullback lemma supplies separators for the translate.

6. **Convert both separation bounds into the stated degree bound.**  
   The [homogeneous separation theorem](../deobfuscated/Arithmetic/project-05/src/P/FilteredPieceLeHomogeneousImage_M89341.lean#L24-L28) turns each family of separators into homogeneous defining equations. The [final degree comparison](../deobfuscated/Arithmetic/project-05/src/P/AckermannFaltingsBounds_M74223.lean#L89-L97) uses $r\le g$ to place both degrees below $(g+2)^{2(g+2)^2}$. Subgroup inclusion gives infinitude of $H'$, and the proved coordinate compatibility and arithmetic dichotomy discharge both inputs of the [general upgrade theorem](../deobfuscated/Arithmetic/project-05/src/P/AckermannFaltingsBounds_M74223.lean#L43-L44).

7. **Transport the results to the public statement.**  
   The [definition and structure correspondences](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosetsProved.lean#L13-L61) identify the two presentations of abelian varieties, charts, logarithmic forms and addition laws. The [bound equivalences](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosetsProved.lean#L63-L107) then transfer the arithmetic conclusions. The combined theorem `EffectiveFaltingsCosetsProof.statement_proved_2` closes all three conjuncts with **no open hypotheses**.

## 4. Verification & Reproducibility

| Project | Proved target | Axiom audit |
|---|---|---|
| `project-05` | [`Statements.EffectiveFaltingsCosetsProved`](../deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosetsProved.lean#L1-L219) | [Verified receipt](../receipts/axioms/project-05__EffectiveFaltingsCosetsProved.txt) |

The receipt verifies all four conclusions in the namespace `EffectiveFaltingsCosetsProof`:

| Theorem | Conclusion |
|---|---|
| `explicit_faltings_cosets_with_vojta_constant` | Explicit Vojta constant and iterated-jump bounds |
| `faltings_cosets_ackermann_bounds` | Ackermann bounds at levels 17 and 18 |
| `faltings_cosets_cut_out_in_weight` | Degree-bounded subgroup and translate, or the level-17 height bound |
| `statement_proved_2` | All three conclusions together |

Each depends only on `propext`, `Classical.choice` and `Quot.sound`.

Rebuild from the `project-05` project root with Lean `v4.34.1` and Mathlib `d13f23b7`:

```bash
lake build Statements.EffectiveFaltingsCosetsProved
```
