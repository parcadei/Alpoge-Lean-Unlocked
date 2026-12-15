# Bombieri–Lang Heights

> **Verification status:** Lean `v4.34.1` (Mathlib `d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Projects `project-04`, `project-05`, `project-09`

## 1. What the Theorem Asserts

How large can the height of a rational point be before the equations it satisfies force it onto a positive-dimensional variety that is not of general type?

The verified theorem gives an **explicit height bound or a geometrically special alternative**. Both the height bound and the complexity of the exceptional geometry are uniform in the input equations. Three complementary formulations cover equations, differential forms, and effective computation; their conjunction is [`BombieriLangHeights.Statement`](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L412-L424).

### The projective height dichotomy

Write $h(y)=\operatorname{logHeight}(y)$, $d=[F:\mathbb Q]$, and $D_F=1+\log|\operatorname{disc}(F)|$ for a number field $F$. An integer polynomial $P$ has **size at most $g$** if

$$
\deg P\le g,\qquad \sum_\alpha |P_\alpha|\le 2^g.
$$

A tuple is *exceptional at size $g$* if some nonzero integer polynomial of that size vanishes on it. A tuple $y$ *specializes* $x$ if every integer polynomial vanishing on $x$ also vanishes on $y$. These are the precise [complexity and specialization predicates](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L13-L26).

The geometric object in the theorem is a [site](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L176-L195): a characteristic-zero field $K=\mathbb Q(x_0,\ldots,x_M)$ with $x_0=1$, a selected transcendence basis $(x_{T(i)})_{i<n}$, and dual derivations satisfying $D_i(x_{T(j)})=\delta_{ij}$. Its size is at most $s$ if every coordinate $x_b$, together with the selected basis, satisfies a nonzero integer polynomial relation of size at most $s$.

Now put $G(t)=\operatorname{ack}(21,t+5)$. For **every** $g,M\in\mathbb N$ with $M\le g$, every number field $F$, and every $y\in F^{M+1}$ with $y_0=1$, the [projective special alternative](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L321-L323) asserts that either

$$
h(y)\le G(g+d)D_F,
$$

or there exists a site $X$ of dimension $n>0$ and size at most $G(g)$ such that:

- $y$ specializes its coordinate tuple $x$;
- every integer polynomial $\rho$ of size at most $g$ satisfying $\rho(y)=0$ also satisfies $\rho(x)=0$;
- the function field $K/\mathbb Q$ is **not of general type** in the formalized sense.

The two directions of specialization matter. The first places $y$ on the site; the second ensures that the site satisfies **all the original bounded equations** of $y$, not merely a selected subsystem.

### Seven explicit bounds from equations

The equations formulation packages four [projective assertions](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L311-L337) and three [logarithmic assertions](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L349-L376). Each uses the following exact function $G$, with `ack` denoting Lean's Ackermann function.

| Assertion | Projective $G(t)$ | Logarithmic $G(t)$ |
|---|---|---|
| Level | `ack 19 (t + 5)` | — |
| General type | `ack 19 (t + 5)` | `ack 19 (t + 5)` |
| Special alternative | `ack 21 (t + 5)` | `ack 21 (t + 5)` |
| Hyperbolic | `ack 21 (t + 6)` | `ack 21 (t + 5)` |

For homogeneous boundary equations $B_j$ of degrees $e_j$, let $N_B(y)$ denote the [truncated boundary count](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L202-L209). Each finite prime $\mathfrak p$ contributes $\log \mathrm N\mathfrak p$ once if, for every $j$, some coordinate $b$ satisfies $|B_j(y)|_{\mathfrak p}<|y_b|_{\mathfrak p}^{e_j}$. Multiplicities do not increase the contribution.

- **Level.** Given $M+r\le g$, bounded homogeneous boundary data, a site of size at most $g$ on which some $B_j$ is nonzero, and $n+1$ sections of order $1\le m\le g$ with algebraically independent ratios, every specialization $y$ satisfies
  $h(y)\le G(g)N_B(y)+G(g+d)D_F$ unless $y\circ T$ is exceptional at size $G(g)$.
- **General type.** For a general-type site of size at most $g$ with $M\le g$, every specialization satisfies $h(y)\le G(g+d)D_F$ unless $y\circ T$ is exceptional at size $G(g)$. The logarithmic version assumes logarithmic general type with bounded boundary equations of a common degree and adds $G(g)N_B(y)$.
- **Special alternative.** The projective assertion is the dichotomy above. Its logarithmic counterpart requires some $B_j(y)\ne0$, adds the boundary term, and replaces failure of general type by failure of logarithmic general type.
- **Hyperbolic.** For bounded homogeneous equations with an algebraic parameter $\theta$ exceptional at size $g$, the projective bound holds on the nonzero solution cone if it has no nonconstant projective entire curve, or outside a hypersurface modulo which it is hyperbolic. The logarithmic version takes integral $\theta$, removes the common boundary zero locus, and adds the corresponding boundary count.

Here the parameter has weight zero and the projective variables have weight one. In the hyperbolic alternatives, the auxiliary hypersurface must avoid the point, but its size need not be bounded by $g$; see the [weighted forms and cones](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L281-L294) and the [projective hypothesis](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L325-L329).

### Differential forms and effective computation

**Differential forms.** Put $A(t)=\operatorname{ack}(17,t+5)$. For a pair $P$ with bounded coordinates and boundary, choose $n+1$ bounded divisorial forms $f_i$ of order $m$ and twist zero whose ratios $f_i/f_0$, $1\le i\le n$, are algebraically independent over $\mathbb Q$. For every number-field specialization $y$, either $y\circ T$ is exceptional at size $A(g)$ or

$$
\frac{h(y)}{d}\le A(g)\,\frac{N_B(y)}{d}+A(g+d)D_F.
$$

The [boundedness conditions](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L122-L144) require $M+r\le g$, $m+n+1\le g$, and bounded quotient presentations after dividing each $f_i$ by the $m$th power of the chosen logarithmic Jacobian. The [divisorial inequality](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L156-L164) is paired with a second assertion: every logarithmic form is divisorial, for arbitrary order $m$ and twist $k$.

**Effective computation.** There exists a single [partial recursive function](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L384-L408) taking encoded data $(N,w,G,H)$ and a degree $d$. Suppose $w$ defines an irreducible polynomial over $\mathbb Q$ with complex root $\theta$, both complex zero sets are stable under scalar multiplication, and $Z_\theta(G)\setminus\{0\}$ is hyperbolic modulo $Z_\theta(H)$. Then the function returns a natural number $C$ such that, for every degree-$d$ number field $F$, every root $t\in F$ of $w$, and every $y\in Z_t(G)\setminus Z_t(H)$,

$$
h(y)\le C D_F.
$$

The same $C$ works for all such fields and roots. Termination is guaranteed on inputs satisfying the stated hypotheses; the theorem does not require a decision procedure for hyperbolicity.

## 2. The Core Mathematical Strategy

The classical difficulty is that **general type is a property of a function field, whereas height is measured after specialization**. Algebraic independence at the generic point can disappear at a rational point. The proof must therefore control both the height and the complexity of the relation that can arise when independence fails.

The geometric hypothesis makes this problem concrete. In transcendence degree $n$, the [general-type condition](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L36-L60) requires $n+1$ pluriforms in $(\bigwedge^n\Omega_{K/\mathbb Q})^{\otimes m}$, regular at every divisorial valuation, with

$$
\omega_0\ne0,\qquad \omega_i=u_i\omega_0\quad(1\le i\le n),
\qquad u_1,\ldots,u_n\ \text{algebraically independent over }\mathbb Q.
$$

The selected transcendence basis supplies dual derivations, so logarithmic volume forms can be represented by the determinant $\det(D_j u_i/u_i)$. The [section criterion](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L195-L200) tests integrality after dividing by a power of this determinant. Away from the boundary, it also requires the logarithmic coordinates to be valuation units.

The logarithmic theory changes the local condition: [logarithmic pluriforms](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L257-L267) admit integral linear combinations of tensor products of wedges of $dz_i/z_i$, with the $z_i$ required to be units off the boundary. This is where the distinction between ordinary and logarithmic regularity enters the arithmetic argument.

The proof then separates two tasks. An adapted-basis argument produces field and point alternatives from explicit intermediate-field valuation bounds. The field alternative applies when the required valuation criterion holds; the point alternative produces a site where it fails. Because general type implies that criterion, failure on the resulting site proves precisely the negation of general type required by the special alternative.

Complex hyperbolicity supplies a different way to exclude exceptional behavior. A [projective chain](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean#L236-L243) moves along holomorphic unit discs, allowing nonzero rescaling at no cost. A step from $X(0)$ to $cX(a)$ costs $\log((1+|a|)/(1-|a|))$. Hyperbolicity modulo $\Delta$ means that points joined by arbitrarily short chains are proportional or both belong to $\Delta$.

## 3. Step-by-Step Proof Spine

### 1. Obtain the explicit projective growth bound

The projective argument first needs a birational estimate with growth `ack 9 (n + 1)`. The [uniform-point argument](../deobfuscated/Arithmetic/project-04/src/P/UniformPointCondition_M44144.lean#L54-L68) combines period tuples and integer matrix families with bounds for powered evaluations and coordinates of Galois-stable lines. A quartic duplication matrix supplies the bounded-hypersurface criterion used in the local valuation estimate.

That estimate enters a computable induction on normalized monomials. Combining the induction bound with a polynomial filtration gives `sharp_mordell_all_nested_bound_iff_growth`, whose [specialization to the required bound](../deobfuscated/Arithmetic/project-04/src/P/ExistsSubringSpecialization_M28944.lean#L6-L6) discharges the birational hypothesis.

### 2. Turn valuation control into projective height alternatives

The [projective transfer argument](../deobfuscated/Arithmetic/project-04/src/P/HomCongruenceOfTraceNondegenerate_M03969.lean#L28-L46) establishes invariance under field equivalence and combines integral-ideal and prime-ideal valuation criteria to show that general type supplies the required valuation property.

The birational estimate now feeds the intermediate-field valuation theorem. From there, `field_bound_of_adapted_basis` produces field, point, and image estimates. The field estimate gives the general-type bound; the point estimate gives the special alternative by contraposition; number-field specialization converts the point estimate into the hyperbolic bound.

The [three resulting theorems](../deobfuscated/Arithmetic/project-04/src/P/ExistsSubringSpecialization_M28944.lean#L8-L12) are complemented by the independent iterate upper bound `hom_congruence_of_trace_nondegenerate`, which supplies the level assertion.

### 3. Incorporate the boundary through weighted relations

The logarithmic argument needs a different auxiliary estimate: weighted sequence relations with growth $2^{2^{n+12}}$. A [descent theorem to a subfield](../deobfuscated/Arithmetic/project-04/src/P/EncardBoundedPolynomialPairsLe_M71396.lean#L6-L13) supplies exactly this bound.

With those relations available, the [complementary-rank minor argument](../deobfuscated/Arithmetic/project-04/src/P/ExistsMarkedCurveFamily_M97239.lean#L19-L27) combines intermediate-field valuation control with number-field specialization. It produces the logarithmic field, point, and hyperbolic alternatives together. A polynomial valuation bound converts logarithmic general type into the criterion needed by the field estimate and excluded by the exceptional site.

### 4. Assemble all seven equations-based assertions

The public site and the internal residue model carry the same field, coordinates, transcendence basis, and dual derivations. Their [mutually inverse conversions](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeightsProvedA.lean#L33-L41) therefore preserve the witnesses exactly.

The [seven individual equivalences](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeightsProvedA.lean#L60-L92) identify the four projective and three logarithmic conclusions with the public assertions. Their [conjunction](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeightsProvedA.lean#L94-L106) proves `FromEquations`.

### 5. Establish the differential-form inequality

The forms argument assembles [model-lifting principles](../deobfuscated/Arithmetic/project-05/src/P/ModelLiftingPrinciples_M15044.lean#L34-L42) from common-modulus approximation, residue equations, integral denominators, modular independence, integral submodule lifting, and local logarithmic valuation estimates. Together these yield explicit arithmetic inequalities.

The [Ackermann comparison](../deobfuscated/Arithmetic/project-05/src/P/ModelLiftingPrinciples_M15044.lean#L51-L57) enlarges the exceptional threshold and both coefficients in the height inequality. This is legitimate because the pair height and $D_F$ are nonnegative. The [forms theorem](../deobfuscated/Arithmetic/project-05/src/Statements/BombieriLangHeightsProvedC.lean#L24-L35) combines the resulting bound with `height_pair_of_regular`, which supplies the logarithmic-to-divisorial implication.

### 6. Preserve the computable witness under the analytic translation

For the algorithmic formulation, [induction on chains in both directions](../deobfuscated/Arithmetic/project-09/src/Statements/BombieriLangHeightsProvedD.lean#L13-L28) preserves each endpoint and length. Consequently, the public hyperbolicity condition is equivalent to the internal exceptional-set condition, with the same quantification over arbitrarily short chains.

The [computational theorem](../deobfuscated/Arithmetic/project-09/src/Statements/BombieriLangHeightsProvedD.lean#L30-L38) therefore transfers the partial recursive function and its computability proof unchanged. All auxiliary growth and valuation hypotheses have now been discharged: **none of the three proved formulations depends on an open conjecture**.

## 4. Verification & Reproducibility

Each target proves its stated formulation using only `propext`, `Classical.choice`, and `Quot.sound`.

| Project | Proved formulation | Kernel axiom receipt |
|---|---|---|
| `project-04` | [`FromEquations` — `BombieriLangHeightsProofA.statement_proved_2`](../deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeightsProvedA.lean#L105-L106) | [Receipt A](../receipts/axioms/project-04__BombieriLangHeightsProvedA.txt) |
| `project-05` | [`WithForms` — `BombieriLangHeightsProofC.statement_proved_2`](../deobfuscated/Arithmetic/project-05/src/Statements/BombieriLangHeightsProvedC.lean#L34-L35) | [Receipt C](../receipts/axioms/project-05__BombieriLangHeightsProvedC.txt) |
| `project-09` | [`ExplicitlyComputed` — `BombieriLangHeightsProofD.statement_proved_2`](../deobfuscated/Arithmetic/project-09/src/Statements/BombieriLangHeightsProvedD.lean#L37-L38) | [Receipt D](../receipts/axioms/project-09__BombieriLangHeightsProvedD.txt) |

Run each command from its corresponding project root:

```bash
# project-04
lake build Statements.BombieriLangHeightsProvedA

# project-05
lake build Statements.BombieriLangHeightsProvedC

# project-09
lake build Statements.BombieriLangHeightsProvedD
```
