# Serre Uniformity Question

> **Verification status:** Lean `v4.34.1` (Mathlib `d13f23b7`) · Kernel-verified · Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) · Projects: `project-04`, `project-06`, `project-07`, `project-08`

## 1. What the Theorem Asserts

Serre's open image theorem gives eventual surjectivity of the mod-$p$ Galois representation of a fixed elliptic curve without complex multiplication over a number field. The uniformity question asks whether one can choose the exceptional-prime cutoff **before choosing the curve**. The four results here give explicit such cutoffs, including one that grows only quartically with the degree of the ground field.

Let $F$ be any number field, write $d=[F:\mathbb Q]$ and $D_F=\operatorname{disc}(F)$, and let $W$ be a Weierstrass curve over $F$ with $\Delta(W)\ne 0$.

The [non-CM hypothesis](../deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestion.lean#L25-L27) is expressed through complex periods. For every embedding $\iota:F\hookrightarrow\mathbb C$ and every period pair $L$ satisfying

$$
g_2(L)=\frac{c_4(W^\iota)}{12},
\qquad
g_3(L)=\frac{c_6(W^\iota)}{216},
$$

the associated lattice $\Lambda_L$ must satisfy

$$
\forall\alpha\in\mathbb C,\qquad
\alpha\Lambda_L\subseteq\Lambda_L\ \Longrightarrow\ \alpha\in\mathbb Z.
$$

Thus the only complex multipliers carrying the lattice into itself are the ordinary integers.

For a prime $p$, the [Galois-image definitions](../deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestion.lean#L19-L35) ask for an injective additive map $e:\mathbb F_p^2\hookrightarrow W(\overline F)$ whose image contains every point killed by $p$. Because the source is itself killed by $p$, this identifies $\mathbb F_p^2$ with precisely $W[p](\overline F)$.

In these coordinates, a matrix $g$ is realized by Galois if

$$
\exists\,\sigma\in\operatorname{Aut}_F(\overline F),\quad
\forall v\in\mathbb F_p^2,\qquad \sigma(e(v))=e(gv).
$$

Write $G_p$ for the resulting image in $\mathrm{GL}_2(\mathbb F_p)$. The [full statement](../deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestion.lean#L100-L109) is the conjunction of the following four assertions, each quantified over **every** eligible curve and **every** prime strictly above the indicated bound.

| Assertion | Strict lower bound on $p$ | Conclusion |
|---|---|---|
| [WA · Large image](../deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestion.lean#L100-L106) | $2^{2^{2^{20}}}d^4$ | $G_p\supseteq\mathrm{SL}_2(\mathbb F_p)$; full if $p\nmid D_F$ |
| [WB · Strong uniformity](../deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestion.lean#L47-L57) | $2^{2^{2^{360d^2+13}}}$ | $G_p\supseteq\mathrm{SL}_2(\mathbb F_p)$; full if $p\nmid D_F$ |
| [WC · Serre uniformity](../deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestion.lean#L67-L77) | $2^{2^{252500\cdot 2^d+8}}(2+\lfloor\log_2\lvert D_F\rvert\rfloor)^{120}$ | $G_p=\mathrm{GL}_2(\mathbb F_p)$, assuming $p\nmid D_F$ |
| [WD · Uniformity over $\mathbb Q$](../deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestion.lean#L87-L96) | $2^{2^{161}}$ | $G_p=\mathrm{GL}_2(\mathbb F_p)$ for $F=\mathbb Q$ |

Here *full* means equality with $\mathrm{GL}_2(\mathbb F_p)$. The first two bounds depend on $F$ only through $d$; the third also uses the integer binary logarithm of the absolute discriminant. The fourth gives a substantially smaller cutoff over $\mathbb Q$ than substituting $d=1$ into either degree-only bound.

## 2. The Core Mathematical Strategy

The difficulty lies in the order of the quantifiers. A bound involving the height of the individual curve, however explicit, need not remain bounded as the curve varies. The proof must therefore control the arithmetic quantities that obstruct a large image without retaining a curve-dependent constant in the final cutoff.

**The strong-uniformity argument controls a modular level.** For a number field $K$ of degree at most $m$, it supplies a height estimate with parameter $6m$. That estimate bounds a level $N$ satisfying the relevant curve-level condition. The decisive specialization takes $N$ to be the additive order of a point witnessing that condition, turning the level estimate into the uniform elliptic bound required by the Galois-image argument.

The resulting bound is a function of degree alone. Period, ideal, local, and matrix criteria then convert it into a threshold for realizing determinant-one matrices. If $B(d)$ denotes the resulting `degreeBound_1 modular_degree_bound d`, the final numerical comparison is

$$
B(d)+20\le 2^{2^{2^{360d^2+13}}}.
$$

The extra $20$ matters because the proof uses two different conclusions. At a prime dividing $D_F$, the bound $p>B(d)$ suffices for the special linear group. Away from the discriminant, the stronger inequality $p>B(d)+20$ supplies the hypothesis of the full-image theorem.

The distinction is intrinsic to the group structure: once $G_p$ contains $\mathrm{SL}_2(\mathbb F_p)$, the only remaining obstruction to fullness is its determinant image, since

$$
\mathrm{GL}_2(\mathbb F_p)/\mathrm{SL}_2(\mathbb F_p)
\cong\mathbb F_p^\times.
$$

**The quartic argument takes a different route.** It combines an arithmetic approximation inequality involving logarithmic height and field discriminant with a polynomial specialization theorem. The latter controls how local valuations behave under changes of coordinates, using chart differentials, balanced affine rescalings, and a rational matrix estimate derived from local reduction. Together these inputs give a uniform valuation-descent theorem with the explicit coefficient $2^{2^{2^{20}}}$ multiplying $d^4$.

The rational and discriminant-dependent assertions have separate proofs. All four results are unconditional under their stated arithmetic hypotheses: no approximation estimate, level bound, or auxiliary uniformity conjecture remains as an open premise.

## 3. Step-by-Step Proof Spine

### 1. From heights to admissible levels (`project-04`)

The [height argument](../deobfuscated/Arithmetic/project-04/src/P/EllipticHeightBoundOfLe_M83833.lean#L9-L17) first establishes that `rational_height_bound_2` is at least one and that a degree bound can be enlarged while retaining the required height estimate. These are precisely the two numerical inputs to `level_le_admissible_vector_bound`.

To see the scale of the resulting estimate, let $A$ denote the quantity `is_admissible_complex_vector` evaluated at the height parameter `rational_height_bound_2 (6 * m)`, the parameter $1$, and the actual field degree. Writing $k$ for `shifted_commutator_sandwich_eq_zero + 2`, the [uniform level inequality](../deobfuscated/Arithmetic/project-04/src/P/DoubleExponentialAbsorption_M20755.lean#L44-L47) has the form

$$
N\le 6(10^{1800})^2\bigl(360A^k\bigr)^{360}.
$$

The [conversion to an elliptic bound](../deobfuscated/Arithmetic/project-04/src/P/DoubleExponentialAbsorption_M20755.lean#L48-L55) substitutes $N=\operatorname{addOrderOf}(T)$, with $T$ itself witnessing the level condition. It then rewrites the real exponent as a natural power and invokes `explicit_estimate_le_modular_degree_bound`. This yields `elliptic_bound_condition modular_degree_bound`.

### 2. From the elliptic bound to a Galois-image threshold (`project-04`)

A bound on admissible levels is not yet a statement about matrices acting on torsion. The bridge is [`weierstrass_bound_spec_of_elliptic_bound`](../deobfuscated/Arithmetic/project-04/src/P/WeierstrassBoundSpecOfEllipticBound_M08271.lean#L16-L19), which takes any function $B:\mathbb N\to\mathbb N$ satisfying the elliptic bound and produces the Weierstrass bound with cutoff `degreeBound_1 B`.

The reduction supplies nine established inputs to `degree_bound_of_period_condition`: prime and real Weierstrass conditions, a number-field ideal condition, an arithmetic Weierstrass bound, a prime matrix condition, a uniform arithmetic estimate, a local Weierstrass condition, a height-one-place condition, and a Dedekind curve condition. The level bound from Step 1 supplies the remaining input.

### 3. Absorb the constants and separate the discriminant cases (`project-04`)

The [numerical absorption lemma](../deobfuscated/Arithmetic/project-04/src/P/DoubleExponentialAbsorption_M20755.lean#L9-L21) proves that for natural numbers $a,b,c$ with $a+1\le c$, $b+10\le a$, and $4\le a$,

$$
1000\cdot 2^{2^a}+\bigl(2^{2^b}\bigr)^{600}+20
\le 2^{2^c}.
$$

The ten-unit gap absorbs the power $600$ because $600\le 2^{10}$. The remaining one-unit increase in the outer parameter permits squaring $2^{2^a}$, which absorbs both the coefficient $1000$ and the additive margin.

Applying this estimate after unfolding the degree functions gives [the advertised tower bound](../deobfuscated/Arithmetic/project-04/src/P/DoubleExponentialAbsorption_M20755.lean#L23-L33). The [discriminant split](../deobfuscated/Arithmetic/project-04/src/P/DoubleExponentialAbsorption_M20755.lean#L35-L42) then uses the Weierstrass bound directly when $p\mid D_F$ and `elliptic_bound_add_twenty` otherwise. This completes [`StrongUniformity_1`](../deobfuscated/Arithmetic/project-04/src/P/EllipticHeightBoundOfLe_M83833.lean#L31-L33).

### 4. Obtain the quartic bound by valuation descent (`project-06`)

The independent large-image proof brings together two arithmetic inputs.

- **Approximation.** The [fixed-degree inequality](../deobfuscated/Arithmetic/project-06/src/P/FixedDegreeInequality_M99069.lean#L20-L28) constructs the observable required by `explicit_arithmetic_approximation_bound` through prime-level descent, using local submodule conditions, number-field prime estimates, and maps of projective relations. At parameter $10$, the resulting inequality supplies the logarithmic-height estimate in terms of a counting term, logarithmic discriminant, and error.
- **Specialization.** The [local matrix estimate and polynomial projection family](../deobfuscated/Arithmetic/project-06/src/P/ExistsPolynomialSpecialization_M34273.lean#L22-L27) combine chart differential bounds, a Dedekind prime condition obtained from a Witt discriminant condition, and a choice of columns controlling a determinant product. The resulting matrix bound feeds both the prime estimate from Weierstrass reduction and the local valuation-transfer argument.

The [valuation-descent theorem](../deobfuscated/Arithmetic/project-06/src/P/ExistsUniformEventualBound_M38520.lean#L7-L11) combines these inputs. Its parameter comparison requires $9\le e\le a$ and $a+e+36\le b$, and produces `GaloisImages_1.Uniform_1` with coefficient $2^{2^b}$. The explicit instantiation gives $b=2^{20}$, hence the cutoff $2^{2^{2^{20}}}d^4$.

The [public theorem](../deobfuscated/Arithmetic/project-06/src/Statements/SerreUniformityQuestionProvedWA.lean#L16-L22) extracts the first component of this stronger uniformity result for each field, curve, and prime.

### 5. Fix the rational exponent (`project-07`)

Over $\mathbb Q$, the [exponent-shift theorem](../deobfuscated/Arithmetic/project-07/src/P/SerreUniformityOfExponentShift_M10056.lean#L6-L14) obtains two conclusions simultaneously from `uniform_level_bound_and_curve_relation`: rational surjectivity and an auxiliary uniformity bound at the same cutoff. The parameters are fixed by

$$
k=12\cdot5+90=150,\qquad \ell=k+11=161.
$$

The first conclusion gives `serre_uniformity_explicit_bound`, hence full image for every prime $p>2^{2^{161}}$. The second independently exports the accompanying `explicit_uniformity_bound`.

### 6. Identify the discriminant-dependent conclusion (`project-08`)

The [discriminant-dependent theorem](../deobfuscated/Arithmetic/project-08/src/Statements/SerreUniformityQuestionProvedWC.lean#L8-L13) identifies the public proposition `SerreUniformityQuestion.SerreUniformity` with the internal `SerreUniformity_1` by definitional equality. It then transports the proof `SerreUniformity_2` directly, preserving both the exponent $120$ on the logarithmic discriminant factor and the hypothesis $p\nmid D_F$.

## 4. Verification & Reproducibility

Each project exports its corresponding conjunct as `statement_proved_2` in its own namespace. All four axiom receipts list exactly `propext`, `Classical.choice`, and `Quot.sound`.

| Project | Verified target | Axiom receipt |
|---|---|---|
| `project-04` | [`Statements.SerreUniformityQuestionProvedWB`](../deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestionProvedWB.lean#L8-L13) | [WB · Strong uniformity](../receipts/axioms/project-04__SerreUniformityQuestionProvedWB.txt) |
| `project-06` | [`Statements.SerreUniformityQuestionProvedWA`](../deobfuscated/Arithmetic/project-06/src/Statements/SerreUniformityQuestionProvedWA.lean#L8-L22) | [WA · Large image](../receipts/axioms/project-06__SerreUniformityQuestionProvedWA.txt) |
| `project-07` | [`Statements.SerreUniformityQuestionProvedWD`](../deobfuscated/Arithmetic/project-07/src/Statements/SerreUniformityQuestionProvedWD.lean#L8-L13) | [WD · Rational uniformity](../receipts/axioms/project-07__SerreUniformityQuestionProvedWD.txt) |
| `project-08` | [`Statements.SerreUniformityQuestionProvedWC`](../deobfuscated/Arithmetic/project-08/src/Statements/SerreUniformityQuestionProvedWC.lean#L8-L13) | [WC · Serre uniformity](../receipts/axioms/project-08__SerreUniformityQuestionProvedWC.txt) |

Run each command from its corresponding project root:

```bash
# project-04
lake build Statements.SerreUniformityQuestionProvedWB

# project-06
lake build Statements.SerreUniformityQuestionProvedWA

# project-07
lake build Statements.SerreUniformityQuestionProvedWD

# project-08
lake build Statements.SerreUniformityQuestionProvedWC
```
