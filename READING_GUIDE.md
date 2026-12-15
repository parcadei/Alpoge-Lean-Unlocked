# Reading Guide — Navigating the 15-Project Corpus

Opening a `100,481`-file Lean 4 corpus cold is disorienting even after every identifier has been restored.
To make the archive navigable on first contact, the map below separates the shared mathematical engine that powers all `15` Lake packages from six curated **five-step reading trails**—one for each headline theorem family—linking directly to compiled `.lean` files and verified line ranges.

Every linked file belongs to the unmodified `Lean v4.34.1` (`Mathlib d13f23b7`) kernel-verified build (`56/56` proved targets passing with standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).

> **Per-conjecture walkthroughs:** Looking for a dedicated mathematical guide to any specific conjecture? Browse all **`41` proof-grounded guides** in [`guides/README.md`](guides/README.md).

---

## 1. The Shared Engine Across All 15 Projects

Although the archive ships `15` separate Lake packages (`project-01` through `project-13`, `project-zeros`, and `project-zilber-pink`), those packages are not `15` isolated proofs.
Content deduplication by SHA-256 across all `100,481` `.lean` files collapses the codebase by **`2.54×`** into **`39,600` unique file contents** (including `107` statement/bridge files and `17` `Main*.lean` roots). Grouping the three reusable library layers by **module path** (and noting distinct SHA-256 contents where a path varies across projects) exposes the shared architecture:

| Layer | Cross-Project Sharing (by Module Path) | Mathematical Role | Starting Files to Inspect |
| :--- | :--- | :--- | :--- |
| **`src/Q/`** | `62` distinct module paths (`35` in all `15/15` projects; `27` in `14/15`; `119` distinct SHA-256 contents) | Shared foundational machinery: block-matrix vanishing bounds, skew-translation / permutation-group equivariance, short-vector lattice counts, dual coordinate expansions, and valuation normalizations. | [`HomogeneousVanishingBound_M46942.lean`](deobfuscated/Arithmetic/project-11/src/Q/HomogeneousVanishingBound_M46942.lean#L13-L27) · [`FinitePolynomialSystemEstimate_M58372.lean`](deobfuscated/Arithmetic/project-11/src/Q/FinitePolynomialSystemEstimate_M58372.lean#L17-L49) · [`ExistsUniformBoundOfSmallSqIntegral_M87013.lean`](deobfuscated/Arithmetic/project-11/src/Q/ExistsUniformBoundOfSmallSqIntegral_M87013.lean#L11-L17) |
| **`src/P/` (shared spine)** | `1,809` module paths in all `15/15` projects (`3,005` in `≥ 10/15`; `34,860` distinct paths / `38,859` distinct SHA-256 contents) | Core Diophantine and analytic engine: scaled filtrations, Witt-lift evaluations, auxiliary polynomial elimination, prime-power residue estimates, and uniform Galois bounds. | [`ScaledFiltrationCompatibility_M04885.lean`](deobfuscated/Arithmetic/project-11/src/P/ScaledFiltrationCompatibility_M04885.lean) · [`EventuallyUniformGaloisEstimate_M87586.lean`](deobfuscated/Arithmetic/project-11/src/P/EventuallyUniformGaloisEstimate_M87586.lean) · [`ExistsDerivativeOfVanishing_M92897.lean`](deobfuscated/Arithmetic/project-11/src/P/ExistsDerivativeOfVanishing_M92897.lean) |
| **`src/R/`** | `498` module paths (`498` distinct SHA-256 contents) shared identically across `5/15` geometric projects (`project-01`, `02`, `04`, `05`, `09`) | Scheme-theoretic infrastructure and resolution of singularities: smooth centers, boundary pullbacks, open immersions, ideal specialization, and normalized gap bases for higher-dimensional varieties. | [`AffineEmbeddingStageProperty_M43636.lean`](deobfuscated/Arithmetic/project-01/src/R/AffineEmbeddingStageProperty_M43636.lean) · [`BoundaryPullbackConditions_M10522.lean`](deobfuscated/Arithmetic/project-01/src/R/BoundaryPullbackConditions_M10522.lean) · [`SmoothCompOfCenterCondition_M40120.lean`](deobfuscated/Arithmetic/project-01/src/R/SmoothCompOfCenterCondition_M40120.lean) |

### Reading Strategy

Start **top-down from `Statements/*Proved*.lean`** rather than bottom-up from `Q/`.
Because each `Statements/*Proved*.lean` wrapper is a concise bridge (`4–50` lines in most packages) proving by `rfl` or explicit equivalence that the internal theorem matches the public statement in `Statements/<Conjecture>.lean`, reading downward immediately locates the one or more `P/` assembly modules where the main pieces meet.

---

## 2. Six Five-Step Reading Trails (Headline Theorem Families)

### Trail 1 — Rational `abc` (plus Effective Roth & Subspace) · `project-11`

Because `project-11` carries only `3,362` `P/` modules and omits the `R/` scheme layer altogether, it is the cleanest self-contained entry point to the Diophantine engine.
The proof pairs a uniform prime-residue cardinality bound with an auxiliary polynomial elimination step evaluated along Witt-vector lifts:

1. **Entry bridge (`rfl` type match + export):** [`Statements/AbcInequalityRationalsProved.lean`](deobfuscated/Arithmetic/project-11/src/Statements/AbcInequalityRationalsProved.lean#L5-L17) — checks definitional equality of the public definitions and identifies `AbcInequalityRationals.Statement` directly with `w_arith.abc_inequality`.
2. **Final assembly (`abc` + companion logarithmic gap):** [`P/UniformCardinalityBoundForPrimeResidue_M51623.lean`](deobfuscated/Arithmetic/project-11/src/P/UniformCardinalityBoundForPrimeResidue_M51623.lean#L25-L42) — assembles `PrimeSumEstimates.finite_place_subring` and projects `.1` to obtain `abc_inequality`.
3. **Differential cardinality & tower reduction:** [`P/UniformDifferentialCardinalityBound_M95433.lean`](deobfuscated/Arithmetic/project-11/src/P/UniformDifferentialCardinalityBound_M95433.lean#L17-L34) — derives `abc_inequality_and_rational_abc_condition` from the uniform differential cardinality estimate.
4. **Prime-power & parameter bounds:** [`P/PrimePowerBound_M02305.lean`](deobfuscated/Arithmetic/project-11/src/P/PrimePowerBound_M02305.lean#L28-L33) and [`P/SetLintegralLeMulOfSubset_M45407.lean`](deobfuscated/Arithmetic/project-11/src/P/SetLintegralLeMulOfSubset_M45407.lean#L24-L49) — establish the prime-power lift estimates and exponential degree-parameter bounds.
5. **Auxiliary elimination & Witt-lift evaluation:** [`P/PolynomialEliminationConditionHolds_M58921.lean`](deobfuscated/Arithmetic/project-11/src/P/PolynomialEliminationConditionHolds_M58921.lean#L41-L52), [`P/EvalWittLiftEqFrobeniusEval_M03901.lean`](deobfuscated/Arithmetic/project-11/src/P/EvalWittLiftEqFrobeniusEval_M03901.lean#L10-L21) (plus polynomial extension comparison at [`#L85-L94`](deobfuscated/Arithmetic/project-11/src/P/EvalWittLiftEqFrobeniusEval_M03901.lean#L85-L94)), and [`P/HeightMarginInequality_M10113.lean`](deobfuscated/Arithmetic/project-11/src/P/HeightMarginInequality_M10113.lean#L33-L76) — construct the auxiliary polynomial, compare Witt lifts with Frobenius evaluations, and discharge the place-level vanishing bound.

*Same-project companions:* [`EffectiveRothProved.lean`](deobfuscated/Arithmetic/project-11/src/Statements/EffectiveRothProved.lean#L4-L13) → [`P/Statement_M45653.lean`](deobfuscated/Arithmetic/project-11/src/P/Statement_M45653.lean#L6-L17) · [`EffectiveSubspaceProved.lean`](deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspaceProved.lean) → [`P/Statement_M50883.lean`](deobfuscated/Arithmetic/project-11/src/P/Statement_M50883.lean#L12-L37) · [`MordellPlaneCurvesProved.lean`](deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurvesProved.lean) → [`P/Statement_M09518.lean`](deobfuscated/Arithmetic/project-11/src/P/Statement_M09518.lean#L6-L16).

---

### Trail 2 — Effective & Sharp Mordell (plus Skolem Problem) · `project-03`

Still without requiring the `R/` scheme layer, `project-03` packs `9` proved targets—including Effective Mordell, Effective Ridout, Erdős–Szemerédi, Fueter–Pólya Explicit, Uniform Mordell Count Sharp (`Count`), and the Skolem & Skolem Positivity problems:

1. **Entry bridge:** [`Statements/EffectiveMordellProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellProved.lean#L13-L27) — bridges `PlaneGenus` and exports both `EffectiveMordell.Statement` and `JointStatement`.
2. **Galois-equivariant plane data:** [`P/EnergyGapLePerturbedNormSq_M87023.lean`](deobfuscated/Arithmetic/project-03/src/P/EnergyGapLePerturbedNormSq_M87023.lean#L9-L50) — builds `GaloisEquivariantPlaneData` by reducing coordinate heights through the auxiliary-polynomial bound transfer.
3. **Curve equation & homogeneous coefficient bounds:** [`P/CurveEquationBounds_M73700.lean`](deobfuscated/Arithmetic/project-03/src/P/CurveEquationBounds_M73700.lean#L12-L60) — packages `homogeneous_coefficient_bound` and `curve_equation_bounds`.
4. **Genus ↔ differential basis equivalence & Ackermann growth:** [`P/PlaneGenusIffIntermediateFieldEquation_M01366.lean`](deobfuscated/Arithmetic/project-03/src/P/PlaneGenusIffIntermediateFieldEquation_M01366.lean#L7-L13) exports three separate results in the same module (`effective_growth_ack_add_five` for `ack 28 (b + 5)`, `uniform_mordell_bound_holds`, and `plane_genus_iff_intermediate_field_equation`), backed by [`P/GenusEqIffExistsDifferentialBasis_M59770.lean`](deobfuscated/Arithmetic/project-03/src/P/GenusEqIffExistsDifferentialBasis_M59770.lean#L7-L34) for smooth plane models (`Genus_1 Ω g`).
5. **Model-lifting hub:** [`P/DifferentialMembershipIff_M38697.lean`](deobfuscated/Arithmetic/project-03/src/P/DifferentialMembershipIff_M38697.lean#L92-L185) — instantiates `ModelLiftingPrinciples` to derive `GeometricAuxiliaryHypotheses` and `punctured_curve_sections_hold`.

*Same-project highlights:* [`Statements/SkolemProblemProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblemProved.lean#L9-L50) · [`Statements/SkolemPositivityProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivityProved.lean) · [`Statements/UniformMordellCountSharpProvedC.lean`](deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharpProvedC.lean).

---

### Trail 3 — Bombieri–Lang, Shafarevich & Higher-Dimensional Geometry · `project-01` (with `R/`)

To lift the arithmetic engine from curves to higher-dimensional hyperbolic varieties, `project-01` (along with `project-02`, `04`, `05`, and `09`) brings in the shared `498`-module `R/` scheme-theoretic resolution layer:

1. **Entry bridge:** [`Statements/BombieriLangConjectureProvedB.lean`](deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjectureProvedB.lean#L6-L48) — proves the equivalence between `SchemeSetting.Model` and `ProjectiveImageCriterion` and exports `LangVojtaFiniteness`.
2. **Smooth-center resolution & model-lifting hub:** [`P/ModelLiftingPrinciples_M33423.lean`](deobfuscated/Arithmetic/project-01/src/P/ModelLiftingPrinciples_M33423.lean#L42-L152) — builds `SmoothCenterResolutionWithNormalizedGap` and `ModelLiftingPrinciples`, outputting `bombieri_lang_height_bound_holds` and `height_filtration_condition_holds`.
3. **Hyperbolic finiteness assembly:** [`P/HyperbolicFiniteness_M20254.lean`](deobfuscated/Arithmetic/project-01/src/P/HyperbolicFiniteness_M20254.lean#L9-L22) — establishes `HyperbolicFinite_1` and finiteness of the projective locus over finite extensions.
4. **Height-to-conjecture reduction schema:** [`P/ModelLiftingPrinciples_M91906.lean`](deobfuscated/Arithmetic/project-01/src/P/ModelLiftingPrinciples_M91906.lean#L6-L15) — records the implication chain linking height growth and dominating transcendence bases to uniform Bombieri–Lang.
5. **Syzygy iteration & ideal-sheaf restriction (`P/` → `R/` seam):** [`P/ExistsBoundAfterMatrixMap_M64292.lean`](deobfuscated/Arithmetic/project-01/src/P/ExistsBoundAfterMatrixMap_M64292.lean#L1-L30) — imports scheme ideal-sheaf machinery from `R.SchemeSectionProperty_M68094` and proves `iterate_syzygy_pair_preserves_predicate`.

*Related geometric targets:* [`project-02/BogomolovMiyaokaYauProved.lean`](deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYauProved.lean) · [`project-02/EffectiveFaltingsProved.lean`](deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltingsProved.lean) · [`project-06/VojtaConjectureProved.lean`](deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjectureProved.lean#L4-L5).

---

### Trail 4 — Zilber–Pink Conjecture & Heights · `project-zilber-pink`

In `project-zilber-pink` (`12,542` `P/` modules), $p$-adic and complex partial-derivative valuations, cubic-splitting height data, and adjoint-triple polynomial methods combine to bound unlikely intersections in pure and mixed Shimura varieties:

1. **Entry bridge:** [`Statements/ZilberPinkConjectureProvedC.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjectureProvedC.lean#L5-L6) (companion heights target: [`Statements/ZilberPinkHeightsProvedC.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeightsProvedC.lean)).
2. **Matrix height bound & finiteness package:** [`P/AdmissibleMatrixHeightBoundAndComparis_M06008.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/P/AdmissibleMatrixHeightBoundAndComparis_M06008.lean#L5-L12) — extracts `admissible_matrix_height_bound_and_comparison`, `weighted_orbit_add_submonoid`, and `finiteness` from one shared matrix conjunction.
3. **Finite-scale hypotheses from cubic splitting:** [`P/FiniteScaleOfCubicSplitting_M06673.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/P/FiniteScaleOfCubicSplitting_M06673.lean#L5-L8) and [`P/FiniteScaleMatrixConditions_M91883.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/P/FiniteScaleMatrixConditions_M91883.lean#L5-L7) — discharge `ArithmeticDifferentials.FiniteScaleHypotheses` and feed them into Lie-reduction valuation bounds.
4. **Uniform Galois & height estimates:** [`P/EventuallyUniformGaloisEstimate_M08372.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/P/EventuallyUniformGaloisEstimate_M08372.lean#L7-L20) — specializes to `DedekindArithmetic.both` to derive `zilber_pink_height_condition_1`, `torsion_conjecture`, and `IntegralityAndDegreeGrowthBounds`.
5. **Adjoint-triple polynomial method & differential separation:** [`P/PolynomialAndDedekindConditionsOfLifti_M43514.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/P/PolynomialAndDedekindConditionsOfLifti_M43514.lean#L12-L31) and [`P/CoefficientPropertyOfFiniteExpansion_M87869.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/P/CoefficientPropertyOfFiniteExpansion_M87869.lean#L9-L11) — establish `adjoint_triple_polynomial_method` and `arithmetic_zilber_pink_condition`.

---

### Trail 5 — Extended Riemann Hypothesis (ERH) · `project-zeros`

Inside `project-zeros` (`6,483` `P/` modules + `35` core `Q/` modules), the direct ERH deduction combines a Dirichlet-series condition with the Dedekind-zeta condition, while a companion Galois-tower argument builds height-one prime representations alongside it (see [`guides/ExtendedRiemannHypothesis.md`](guides/ExtendedRiemannHypothesis.md) for the full separation):

1. **Entry bridge:** [`Statements/ExtendedRiemannHypothesisProvedB.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/ExtendedRiemannHypothesisProvedB.lean#L8-L12) — matches `ExtendedRiemannHypothesis.Statement` definitionally (`rfl`) to `proved_ExtendedRiemannHypothesis_Statement`.
2. **Direct ERH assembly & companion Galois-tower exports:** [`P/ProvedExtendedRiemannHypothesisStateme_M80051.lean`](deobfuscated/Arithmetic/project-zeros/src/P/ProvedExtendedRiemannHypothesisStateme_M80051.lean#L11-L24) — discharges `proved_ExtendedRiemannHypothesis_Statement` directly, and separately exports the companion height-one prime results (`prime_ideal_condition_holds_3` and `galois_representation_at_height_one_primes`).
3. **Analytic deduction & companion Galois-tower relation:** [`P/GaloisTowerModuleRelation_M05175.lean`](deobfuscated/Arithmetic/project-zeros/src/P/GaloisTowerModuleRelation_M05175.lean#L23-L77) — separates the direct ERH implication (`statement_of_dedekind_zeta_condition` at `#L72-L73`) from the companion `galois_tower_module_relation` and `prime_ideal_condition_of_dedekind_zeta`.
4. **Ideal-character Dirichlet series continuation:** [`P/ErhDirichletSeriesCondition_M73338.lean`](deobfuscated/Arithmetic/project-zeros/src/P/ErhDirichletSeriesCondition_M73338.lean#L14-L46) — bridges `IdealCharacterData` and supplies `erh_dirichlet_series_condition_1` (used in the direct ERH proof) alongside `extended_rh_dirichlet_series_condition` (used in the companion tower proof).
5. **Dedekind-zeta & character-invariance inputs:** [`P/ArithmeticPlaceHypotheses_M26845.lean`](deobfuscated/Arithmetic/project-zeros/src/P/ArithmeticPlaceHypotheses_M26845.lean#L13-L20) supplies `dedekind_zeta_condition` to the direct ERH assembly, while [`P/CharacterInvarianceConditionHolds_M58902.lean`](deobfuscated/Arithmetic/project-zeros/src/P/CharacterInvarianceConditionHolds_M58902.lean#L21-L24) supplies `character_invariance_condition` to the companion Galois-tower deduction.

---

### Trail 6 — Artin Holomorphy & Dedekind Conjecture · `project-zeros`

Sharing the same `project-zeros` package, Artin holomorphy and the Dedekind zeta-quotient conjecture sit atop a compact spine built from prime-measure integrals and induced Galois representations:

1. **Artin entry bridge:** [`Statements/ArtinHolomorphyProved.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/ArtinHolomorphyProved.lean#L4) — exports `ArtinHolomorphy.Statement` in four lines.
2. **Place-and-measure assembly:** [`P/ArtinHolomorphyOfPlaceAndMeasure_M13623.lean`](deobfuscated/Arithmetic/project-zeros/src/P/ArtinHolomorphyOfPlaceAndMeasure_M13623.lean#L7-L16) and [`P/ArtinHolomorphyOfPlaceAndMeasure_M86128.lean`](deobfuscated/Arithmetic/project-zeros/src/P/ArtinHolomorphyOfPlaceAndMeasure_M86128.lean#L7-L21) — discharge `proved_ArtinHolomorphy_Statement` from `ArithmeticPlaceHypotheses` and `uniform_measure_condition`.
3. **Measure & place inputs:** [`P/UniformMeasureConditionHolds_M42831.lean`](deobfuscated/Arithmetic/project-zeros/src/P/UniformMeasureConditionHolds_M42831.lean#L18-L25) and [`P/ArithmeticPlaceHypotheses_M26845.lean`](deobfuscated/Arithmetic/project-zeros/src/P/ArithmeticPlaceHypotheses_M26845.lean#L13-L20) — supply those two hypotheses unconditionally.
4. **Dedekind entry bridges:** [`Statements/DedekindConjectureProvedC.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/DedekindConjectureProvedC.lean#L8-L34) and [`Statements/DedekindConjectureProvedE.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/DedekindConjectureProvedE.lean) → [`P/DedekindExtensionConditionHolds_M72031.lean`](deobfuscated/Arithmetic/project-zeros/src/P/DedekindExtensionConditionHolds_M72031.lean#L6-L12).
5. **Induced characters & Galois series linearity:** [`P/DedekindZetaEqExpGaloisSeries_M13345.lean`](deobfuscated/Arithmetic/project-zeros/src/P/DedekindZetaEqExpGaloisSeries_M13345.lean#L22-L80) — constructs `exists_induced_trivial_representation`, `exists_character_of_subgroup_pair`, and `galois_series_sub` / `galois_series_add` to factor Dedekind zeta quotients through Artin $L$-functions.

---

## 3. Quick Lookup: All 15 Projects by Mathematical Topic

| Project | Main Conjectures Proved | Key Entry Directory |
| :--- | :--- | :--- |
| `project-01` | Bombieri–Lang (`B`), Lang–Silverman, Shafarevich Varieties (`A`/`B`), Sharp Szpiro (`F`), Torsion | [`project-01/src/Statements/`](deobfuscated/Arithmetic/project-01/src/Statements/) |
| `project-02` | Relative `abc` (`B`), Bogomolov–Miyaoka–Yau, Effective Faltings, Effective Shafarevich, Sharp Mordell | [`project-02/src/Statements/`](deobfuscated/Arithmetic/project-02/src/Statements/) |
| `project-03` | Effective & Sharp Mordell (`A`), Effective Ridout, Erdős–Szemerédi, Fueter–Pólya Explicit, Height, Skolem & Positivity, Uniform Mordell Count Sharp (`C`) | [`project-03/src/Statements/`](deobfuscated/Arithmetic/project-03/src/Statements/) |
| `project-04` | Bombieri–Lang Heights (`A`) & Hypersurface, Serre Uniformity (`WB`), Uniform Bombieri–Lang | [`project-04/src/Statements/`](deobfuscated/Arithmetic/project-04/src/Statements/) |
| `project-05` | Bombieri–Lang (`A`) & Heights (`C`), Effective Faltings Cosets, Fueter–Pólya (`B`), Szpiro (`A`) | [`project-05/src/Statements/`](deobfuscated/Arithmetic/project-05/src/Statements/) |
| `project-06` | Effective Mordell Sharp (`B`), Serre Uniformity (`WA`), Vojta Conjecture | [`project-06/src/Statements/`](deobfuscated/Arithmetic/project-06/src/Statements/) |
| `project-07` | Fueter–Pólya (`A`), Polynomial Values (`A`/`B`), Serre Uniformity (`WD`) | [`project-07/src/Statements/`](deobfuscated/Arithmetic/project-07/src/Statements/) |
| `project-08` | Serre Uniformity (`WC`), Uniform Mordell Count & Sharp (`M`) | [`project-08/src/Statements/`](deobfuscated/Arithmetic/project-08/src/Statements/) |
| `project-09` | Bombieri–Lang Heights (`D`) | [`project-09/src/Statements/`](deobfuscated/Arithmetic/project-09/src/Statements/) |
| `project-10` | Szpiro Conjecture (`B`) & Sharp (`Q`) | [`project-10/src/Statements/`](deobfuscated/Arithmetic/project-10/src/Statements/) |
| `project-11` | Rational `abc`, Class Groups & Fields, Effective Roth, Effective Subspace, Mordell Plane Curves | [`project-11/src/Statements/`](deobfuscated/Arithmetic/project-11/src/Statements/) |
| `project-12` | Four-Term Equation (`A`; diagonal surface off-lines height bound, `N ≥ 7`, `N ≠ 8`) | [`project-12/src/Statements/`](deobfuscated/Arithmetic/project-12/src/Statements/) |
| `project-13` | `abc` over Number Fields & Relative `abc` (`A`) | [`project-13/src/Statements/`](deobfuscated/Arithmetic/project-13/src/Statements/) |
| `project-zeros` | Extended Riemann Hypothesis (`B`), Artin Holomorphy, Dedekind Conjecture (`C`/`E`) | [`project-zeros/src/Statements/`](deobfuscated/Arithmetic/project-zeros/src/Statements/) |
| `project-zilber-pink` | Zilber–Pink Conjecture (`C`) & Zilber–Pink Heights (`C`) | [`project-zilber-pink/src/Statements/`](deobfuscated/Arithmetic/project-zilber-pink/src/Statements/) |
