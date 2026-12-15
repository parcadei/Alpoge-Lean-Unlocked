# Bogomolov–Miyaoka–Yau

> **Verification status:** Lean `v4.34.1` · Mathlib `d13f23b7` · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Project `project-02`

## 1. What the Theorem Asserts

The arithmetic Bogomolov–Miyaoka–Yau inequality controls two measures of the complexity of a curve over a number field: the arithmetic self-intersection of its relative dualising sheaf and the total thickness of the nodes in its singular fibres. The controlling quantities are the discriminant of the ground field and the primes of bad reduction.

The [formal statement](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L320-L327) proves **four inequalities with a single computable error term**, together with six results establishing the geometric and arithmetic properties of the quantities involved.

### The curves and their arithmetic invariants

Fix $g,d,n\in\mathbb N$ with $g\ge 2$, and let $\varepsilon\in\mathbb R$ satisfy $\varepsilon\ge 1/(n+1)$. Let $F$ be a number field with $[F:\mathbb Q]\le d$, and let $C/F$ be a smooth, proper, geometrically integral curve of genus $g$. Here the [genus](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L15-L46) is the $F$-dimension of the space of Kähler differentials regular at every point of $C$.

Let $E/F$ be an extension of number fields, let $C'/E$ be the base change of $C$, and suppose that $C'$ admits a stable model $f:\mathcal X\to\operatorname{Spec}\mathcal O_E$ with generic-fibre map $i:C'\to\mathcal X$.

For $m=1,2$, choose [frame data](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L171-L178) $(\xi_m,s_m,t_m)$ for the integral global $m$-fold differentials on this model. Write $D_m=\operatorname{detDegree}(C',2,\xi_m,s_m,t_m)$, where the explicit argument $2$ is the norm parameter in **both** degrees; the order $m$ is determined by the sections. Define

$$
\kappa=\frac{D_2-D_1}{[E:F]},\qquad
\delta=\frac{\operatorname{nodeSum}(f)}{[E:F]},\qquad
\Delta=\log|\operatorname{discr}F|.
$$

The first invariant compares [arithmetic determinant degrees](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L162-L187). The second counts geometric nodes with multiplicity: a node $q$ above $\mathfrak P$ with étale-local equation $xy=\pi^{m_q}$ contributes $m_q\log\mathrm N\mathfrak P$ to [`nodeSum`](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L250-L251).

### Two ways to measure bad reduction

For each nonzero prime $\mathfrak l$ of $\mathcal O_F$, put $L_{\mathfrak l}=\log\mathrm N\mathfrak l$. Consider all models $M$ of $C$ over the valuation ring at $\mathfrak l$, and write $Q_M$ for their respective sets of geometric nodes in the special fibre.

The [local invariants](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L240-L248) distinguish the number of nodes from their thicknesses. The first simply counts:

$$
\nu_{\mathfrak l}=\inf_M \#Q_M\in\mathbb N\cup\{\infty\},
\qquad S=\{\mathfrak l:\nu_{\mathfrak l}\ne 0\}.
$$

The second weights each node by the **reciprocal** of its thickness. Set

$$
\rho(g,s)=
\begin{cases}
3s,&3s\le g-1,\\
2g-2-\dfrac{(g-1)^2}{3s},&3s>g-1,
\end{cases}
$$

$$
\tau_{\mathfrak l}=
\inf\left(\{2g-2\}\cup
\left\{\rho\left(g,\sum_{q\in Q_M}\frac1{m_q}\right):M\text{ a local model}\right\}\right).
$$

The inserted value $2g-2$ matters: if no local model exists, then $\nu_{\mathfrak l}=\infty$ and $\tau_{\mathfrak l}=2g-2$. When a model does exist, a thick node contributes less to its local estimate than a thin one, even though it contributes more to the global invariant $\delta$.

### The four uniform inequalities

There exists a [computable function](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L313-L314) $A:\mathbb N^3\to\mathbb N$ such that, for **every** choice of parameters, fields, curves, stable model and frames above, the set $S$ is finite and the following [four bounds](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L280-L288) hold simultaneously, with $B=A(g,d,n)$:

$$
\begin{aligned}
\kappa &\le (2g-2+\varepsilon)\Delta
 +(1+\varepsilon)\sum_{\mathfrak l}
 \min(2g-2,3\nu_{\mathfrak l})L_{\mathfrak l}+B,\\
\delta &\le (4g+2+\varepsilon)
 \left(\Delta+\sum_{\mathfrak l\in S}L_{\mathfrak l}\right)+B,\\
\kappa &\le (2g-2+\varepsilon)\Delta
 +\sum_{\mathfrak l\in S}(\tau_{\mathfrak l}+\varepsilon)L_{\mathfrak l}+B,\\
\delta &\le (4g+2+\varepsilon)\Delta
 +\sum_{\mathfrak l\in S}
 \left(\frac{2g+1}{g-1}\tau_{\mathfrak l}+\varepsilon\right)L_{\mathfrak l}+B.
\end{aligned}
$$

The first pair uses node counts or merely the support of bad reduction. The second retains thickness information. For example, in genus $2$, a local model with a single node of thickness $m\ge 3$ gives $\tau_{\mathfrak l}\le 3/m$, whereas the coarse node-count coefficient for $\nu_{\mathfrak l}=1$ is $2$.

### The six companion conclusions

| Conclusion | Mathematical content |
|---|---|
| [`SectionIdentities`](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L194-L199) | Nonempty charts restrict injectively to the function field and determine unique differential generators. Integral global sections form a finite module and span the regular pluriforms over $E$. |
| [`DegreeIdentities`](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L201-L209) | Frames exist for every transcendental coordinate. The exterior index and norm are finite and positive, with the prescribed change-of-frame identities for the determinant degree. |
| [`NodeIdentities`](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L229-L234) | Non-smooth points are thick nodes. Their positive thickness is unique and independent of the uniformizer, and only finitely many nodes occur globally. |
| [`RankEq`](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L271-L272) | For $g\ge 2$, the integral section module has rank $g$ in order $1$ and $(2m-1)(g-1)$ in every order $m\ge 2$. |
| [`FibreIdentities`](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L274-L278) | The model condition is equivalent to the generic-fibre pullback, properness, flatness and the prescribed formally smooth or nodal geometric fibres. |
| [`GlobalModel`](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L300-L301) | At least one smooth curve over $\mathbb Q$ of genus at least $2$ admits a stable model over $\mathcal O_{\mathbb Q}$. |

## 2. The Core Mathematical Strategy

The difficulty is that the two sides of the inequality measure degeneration in fundamentally different ways. The left side sees integral lattices, complex norms and actual node thicknesses after extending the field. The right side must control all of this using arithmetic data over $F$, with an error independent of the particular curve and extension.

**From local equations to arithmetic degrees.** The formalization describes dualising derivations through [Jacobian determinants](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L105-L111). Their differential generators cut out the integral section module by intersecting the modules allowed on individual charts. At finite places, the exterior index measures the quotient of the top exterior power by the frame wedge. At complex places, the [wedge norm](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean#L162-L183) takes an infimum of products of integrals over determinant-one changes of coordinates. Thus the determinant degree accounts for both integral and archimedean data.

**From valuation growth to uniform estimates.** The proof derives valuation-growth estimates and combines them with prime-block hypotheses and an absolute-value bound to obtain a Witt homogeneous certificate. Its lifting principles supply compatibility, local trivializations of constant fibres, analytic differential data and bounds at places. These join geometric reduction and modular linear independence in a [single proved collection of estimates](../deobfuscated/Arithmetic/project-02/src/P/DifferentialMembershipIff_M16073.lean#L7-L16), `NormalLevelSubgroup`.

**From existence to computability.** A uniform existence theorem alone would not produce an algorithm for the error term. The effective argument instead bounds an irreducible polynomial presentation of the curve, then uses polynomial lifting and arithmetic ideal estimates to control residue degrees and sums of logarithmic norms. The explicit auxiliary growth function is $b\mapsto\operatorname{ack}(28,b+5)$. This is a computable input to the construction, **not** an asserted closed formula for $A(g,d,n)$.

## 3. Step-by-Step Proof Spine

### 1. Establish the shared valuation and lifting estimates

The proof of [`rational_functional_value`](../deobfuscated/Arithmetic/project-02/src/P/DifferentialMembershipIff_M16073.lean#L7-L16) first obtains valuation growth from auxiliary bounds. That growth supplies the input to `core_data_of_valuation_growth`. The resulting Witt data yield a compatibility condition, which in turn yields the auxiliary bound needed for the place and initial-condition estimates. Together these establish `NormalLevelSubgroup` without assuming it as a hypothesis.

### 2. Recover the geometric identities and an actual stable model

The shared estimates feed four separate deductions in [`differential_membership_iff`](../deobfuscated/Arithmetic/project-02/src/P/DifferentialMembershipIff_M16073.lean#L18-L19): two submodule results, a geometric inequality and a Dedekind bound. Their four conclusions supply the section, degree, node and rank components of the final equivalence.

The existence claim needs additional geometric data. Combining the same estimates with two components of a marked-curve family gives [`scheme_condition_10`](../deobfuscated/Arithmetic/project-02/src/P/DifferentialMembershipIff_M16073.lean#L27), the input for the global-model conclusion.

### 3. Characterize models through their geometric fibres

The [fibre equivalence](../deobfuscated/Arithmetic/project-02/src/P/BmyConditionOfGeometricAndDedekindHyps_M52224.lean#L8-L11) works in both directions. Starting from a model, the proof retains its generic fibre, properness and flatness, then uses the geometric inequality to obtain the required stalk condition. Conversely, it retains those three structural properties and reconstructs the remaining model data through `proper_of_geometric_fiber_stalks` and `exists_curve_derivation_bound`.

The [unconditional specialization](../deobfuscated/Arithmetic/project-02/src/P/BogomolovMiyaokaYauConditionHolds_M04018.lean#L6) supplies the shared estimates, their geometric inequality and `dedekind_field_condition_holds_16`.

### 4. Turn effective growth into a bounded polynomial presentation

The [presentation argument](../deobfuscated/Arithmetic/project-02/src/P/PolynomialAndDedekindConditionsOfLifti_M92107.lean#L11-L21) extracts a coordinate $z$ and an irreducible relation $G$ from the effective growth estimate. To compare the resulting height bound with the required iterate bound, it uses the elementary inequality

$$
\frac{1}{[F:\mathbb Q]}\sum_{\mathfrak l\in S}\log\mathrm N\mathfrak l
\le \sum_{\mathfrak l\in S}\log\mathrm N\mathfrak l,
$$

because the sum is nonnegative and $[F:\mathbb Q]\ge 1$. The proof then applies `combine_iterate_bounds`. Separately, [`computable_shifted_ack`](../deobfuscated/Arithmetic/project-02/src/P/PolynomialAndDedekindConditionsOfLifti_M92107.lean#L23-L24) proves computability of the precise growth function by composing the two-variable Ackermann function with the constant $28$ and addition of $5$.

### 5. Lift the polynomial data and close the arithmetic bound

The [polynomial lifting theorem](../deobfuscated/Arithmetic/project-02/src/P/PolynomialAndDedekindConditionsOfLifti_M92107.lean#L32-L41) combines that effective presentation with geometric valuation extension, valued-field transfer, arithmetic ideal estimates and two uniform Galois-measure bounds. It yields three conclusions: a residue-model polynomial-vector condition, computable curve residue-degree bounds and a computable logarithmic norm-sum bound.

The first projection is exactly the lifting input needed by [`coefficient_condition_of_polynomial_system`](../deobfuscated/Arithmetic/project-02/src/P/CoefficientConditionOfPolynomialSystem_M09252.lean#L6). Together with the Dedekind height bound from Step 1 and the arithmetic ideal condition from centered valuations, it establishes the effective coefficient condition.

### 6. Assemble the seven conclusions

The [exported theorem](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYauProved.lean#L10-L17) applies `BogomolovMiyaokaYau_1.iff.mpr` to the coefficient condition, the four projections from Step 2, the fibre equivalence and the global-model witness. Every input is supplied by a proved declaration, so **no auxiliary hypothesis remains open**.

## 4. Verification & Reproducibility

The single verified target covers all seven conjuncts of `BogomolovMiyaokaYau.Statement`.

| Project | Proved target | Axiom audit |
|---|---|---|
| `project-02` | [`Statements.BogomolovMiyaokaYauProved`](../deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYauProved.lean#L1-L19) | [Axiom receipt](../receipts/axioms/project-02__BogomolovMiyaokaYauProved.txt) |

The verified declaration `BogomolovMiyaokaYauProof.statement_proved_2` depends only on `propext`, `Classical.choice` and `Quot.sound`.

From the `project-02` project root, rebuild the target with:

```bash
lake build Statements.BogomolovMiyaokaYauProved
```
