import P.Value_M53424
import P.CommutingNilpotentDerivationReduction_M35277
import P.ExistsAuxiliaryOfOrbitApproximation_M55780
import P.BoundedDegreeRamificationEstimate_M05481

namespace NumberFieldEmbeddings_1.RelativeForm_1

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module ComplexTorusAction exponential_integrability_flag_lifting w_arith.AbelianHeights_1.RelativeForm_1
open scoped Polynomial AlgebraicGeometry

structure ScalarRetractionFamily {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {W : ComplexTorusAction G 1 Γ}
    (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : Fin 8) : Prop where
  embedding : ∀ i, (ψ i).PolarizedTorusEmbedding
  scalar : ∃ d : Fin 8 → ℤ, d i₀ = 1 ∧ ∀ i a, χ.real ((ψ i).real a) = d i • a
  exists_bounded_rational_representation : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).exists_bounded_rational_representation (a i)
  real : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).real (a i)

def geometric_height_condition : Prop := torus_action_principle fun {g _ Γ} X =>
  ∃ (W : ComplexTorusAction (8 * g) 1 Γ) (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : _), ScalarRetractionFamily ψ χ i₀

def torus_embedding_condition_1 {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ComplexTorusAction g k Γ) (e : Alg_100 →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 →
  ∃ Z : Finset Alg_100, ∀ σ : Γ, (∀ z ∈ Z, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

def torus_retraction_condition : Prop := torus_action_principle fun {_ _ Γ} X => ∀ G (W : ComplexTorusAction G 1 Γ) (ψ : Fin 8 → Hom X W) χ i₀, ScalarRetractionFamily ψ χ i₀ →
  (∀ e, torus_embedding_condition_1 X e → torus_embedding_condition_1 W e) ∧ ∀ σ, (∀ b b', W.paired_label_condition σ b b' → X.paired_label_condition σ (χ.real b) (χ.real b')) ∧
    ∀ p, p.Prime → X.prime_action_condition σ p → W.prime_action_condition σ p

noncomputable abbrev level_four_theta_coordinate {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (b : V (Fin G)) (i : FiniteRelationWitnesses (Fin G) 4) : ℂ :=
  theta_series_summand 4 Ω i b

def geometric_degree_condition : Prop := ∀ G Γ (W : ComplexTorusAction G 1 Γ) σ b b', W.weighted_witt_matrix_condition σ (theta_series_summand 4 W.Ω) →
  (W.paired_label_condition σ b b' ↔ w_arith.AbelianHeights_1.RelativeForm_1.paired_label_condition (level_four_theta_coordinate W.Ω) σ.1 b b')

def arithmetic_geometry_condition_30 : Prop := ∀ (K : Equ_100) [NumberField K] (e : Alg_100 →+* ℂ) G M (W : ComplexTorusAction G 1 (bou_100 (e '' K))), G ≠ 0 →
  M ≠ 0 → 4 ∣ M → torus_embedding_condition_1 W e → ∃ (L : Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData G M L), K ≤ L ∧
    finrank ℚ L ≤ finrank ℚ K * integral_degree_bound_7 G 1 M ∧ z.Ω = W.Ω ∧ z.i = e.comp (algebraMap L Alg_100) ∧
    ∀ σ : Eff_100.bou_100 (e '' K),
      (σ.1 ∈ Eff_100.bou_100 (e '' L) → W.weighted_witt_matrix_condition σ (theta_series_summand 4 W.Ω)) ∧
        ((∀ y, (2 * M ^ 4) • y = 0 → W.action σ y = y) → σ.1 ∈ Eff_100.bou_100 (e '' L))

def height_one_prime_extension_condition_1 : Prop := universal_coordinate_lift_property fun {K _ A e _} c u => ∀ k (Z : PeriodCoverData c u k) X, Z.RelativeSlopeMeasure X →
  torus_embedding_condition_1 X e ∧ ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w) (γ : compatible_group_actions K) (σ : Eff_100.bou_100 (e '' K)), iterated_derivative_bound A w → padic_automorphism_condition E.e 1 γ.1 →
    (∀ z, σ.1 (e z) = e (γ.1 z)) → X.prime_action_condition σ E.p

def theta_coordinate_finite_sum_condition : Prop := ∀ [Algebra Alg_100 ℂ] G (Ω : Matrix (Fin G) (Fin G) ℂ) (o : FiniteRelationWitnesses (Fin G) 4 → Alg_100) (m : ℕ), Adj_101 Ω →
  is_etale_polynomial_presentation (algebraMap Alg_100 ℂ) o (exi_109 4 Ω 0) → (∀ b, IsIntegral ℤ (o b) ∧ (o b ≠ 0 → polynomial_generation_over_subrings (o b) m)) →
    exists_addition_and_square_product_formulas (level_four_theta_coordinate Ω) (4 ^ G * m ^ 2)

def chart_good_locus : Prop := ∀ (L : Equ_100) [NumberField L] (κ : Type) [Fintype κ] (y : κ → L),
  (y ≠ 0 → ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y)) ∧
  ∀ H : ℝ, 0 ≤ H → (∀ i, IsIntegral ℤ (y i) ∧ house (y i) ≤ Real.exp H) → ∃ m : ℕ, m ≠ 0 ∧
    Real.log m ≤ Fintype.card κ * (finrank ℚ L * H) ∧ ∀ i, y i ≠ 0 → polynomial_generation_over_subrings (y i) m

noncomputable def rational_shadow_estimate {L : Equ_100} {G δ : ℕ} (v : (Fin δ → Option (Option (Fin G))) → L) :
    (MvPolynomial (Fin G) Alg_100)[X] := ∑ m, .C (.C (v m : Alg_100)) * ∏ j, (m j).elim .X fun o => o.elim 1 fun i => .C (.X i)

def algebraic_polynomial_condition {G : ℕ} (P : (MvPolynomial (Fin G) Alg_100)[X]) : Prop :=
  0 < P.natDegree ∧ (P.map (algebraMap _ (FractionRing (MvPolynomial (Fin G) Alg_100)))).Separable

def SeparatedBasisData {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (f : Option (Fin G) → FiniteRelationWitnesses (Fin G) 4) : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n → (∀ a, MvPolynomial.eval (exi_109 4 Ω a ∘ f) Q = 0) → Q = 0

def period_data_condition (P : ∀ [Algebra Alg_100 ℂ] (G M : ℕ) (L : Equ_100) [NumberField L], AlgebraicPeriodData G M L → Prop) : Prop :=
  ∀ [Algebra Alg_100 ℂ] G M (L : Equ_100) [NumberField L] (z : AlgebraicPeriodData G M L), z.i = exists_valuation_adapted_coordinates L → M ≠ 0 →
    4 * (polynomial_level_bound G 4).factorial ∣ M → P G M L z

def arithmetic_geometry_condition_5 : Prop := period_data_condition fun G _ _ _ z => (∃ f, SeparatedBasisData z.Ω f) ∧ pol_104 (level_four_theta_coordinate z.Ω) G

def arithmetic_scheme_bound_1 : Prop := period_data_condition fun G _ L _ z => ∀ f i, SeparatedBasisData z.Ω f → let δ := polynomial_level_bound G 4
  ∃ v : (Fin δ → Option (Option (Fin G))) → L, algebraic_polynomial_condition (rational_shadow_estimate v) ∧
    logHeight v ≤ (G + 2) ^ δ * ((G + 2) ^ δ * finrank ℚ L + δ * logHeight z.y) ∧ ∀ b, level_four_theta_coordinate z.Ω b (f none) ≠ 0 →
      (rational_shadow_estimate v).eval₂ (MvPolynomial.aeval (exists_embedding_transcendental_image (level_four_theta_coordinate z.Ω) f b)).toRingHom (tangent_minor_cross_identity (level_four_theta_coordinate z.Ω) f b i) = 0

def arithmetic_scheme_lifting_condition : Prop := ∀ (L : Equ_100) [NumberField L] (ι : Type) [Fintype ι] (G δ t : ℕ) (H : ℝ)
  (v : ι → (Fin δ → Option (Option (Fin G))) → L), G + δ + Fintype.card ι + finrank ℚ L ≤ t → 0 ≤ H →
  (∀ i, algebraic_polynomial_condition (rational_shadow_estimate (v i)) ∧ ∀ m, IsIntegral ℤ (v i m) ∧ house (v i m) ≤ Real.exp H) →
    ∃ (u₀ : Fin G → ℤ) (n : ℕ), n ≠ 0 ∧ Real.log n ≤ (t + 2) ^ 9 * (1 + H) ∧ ∀ i,
      IntegralMonicRelation L δ n u₀ (rational_shadow_estimate (v i)).leadingCoeff (rational_shadow_estimate (v i)).integralNormalization

def geometric_degree_bound (G D : ℕ) : ℕ := let t := G + polynomial_level_bound G 4 + 16 ^ G + D
  (t + 2) ^ (2 * t + 14)

def number_field_extension_condition : Prop := period_data_condition fun G _ L _ z => ∀ f D, SeparatedBasisData z.Ω f → finrank ℚ L ≤ D → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ geometric_degree_bound G D * (1 + logHeight z.y) ∧ exists_addition_and_square_product_formulas (level_four_theta_coordinate z.Ω) n ∧
    ∃ u₀ l Φ, w_arith.AbelianHeights_1.RelativeForm_1.arithmetic_system_condition (level_four_theta_coordinate z.Ω) f L (polynomial_level_bound G 4) n u₀ l Φ

def FieldTuple : Prop := universal_coordinate_lift_property fun {_ _ A e _} c u => ∀ k (Z : PeriodCoverData c u k) X G (W : ComplexTorusAction G 1 _)
  (χ : Hom W X) f, Z.RelativeSlopeMeasure X → Function.Surjective χ.real → SeparatedBasisData W.Ω f → letI := e.toAlgebra
    ∃ b, level_four_theta_coordinate W.Ω b (f none) ≠ 0 ∧ AlgebraicIndependent Alg_100 (exists_embedding_transcendental_image (level_four_theta_coordinate W.Ω) f b) ∧
      ∀ O : A.X.left.Opens, Nonempty O → ⊤ ≤ (Z.cover (χ.real b)).derivation_compatibility_of_realizations ⁻¹ᵁ O

def uniform_dimension_bound (M₀ : ℕ → ℕ) (G : ℕ) : ℕ := M₀ G * (4 * (polynomial_level_bound G 4).factorial)

def degree_bound_of_growth_functions (M₀ C : ℕ → ℕ) (g d : ℕ) : ℕ :=
  let D := d * integral_degree_bound_7 (8 * g) 1 (uniform_dimension_bound M₀ (8 * g))
  geometric_degree_bound (8 * g) D * ((C (8 * g + uniform_dimension_bound M₀ (8 * g) + D) + 1) *
    (1 + D * (1 + D.factorial + IdealMatrices.integral_degree_cutoff D)))

def separated_basis_arithmetic_scheme_condition : Prop := w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.ResidueMetricCompatibility → ∀ M₀ C : ℕ → ℕ, Monotone C → (∀ G, M₀ G ≠ 0) →
  (∀ G M, M ≠ 0 → M₀ G ∣ M → period_log_height_discriminant_bound G M fun d => C (G + M + d)) → binary_growth_bound_condition (degree_bound_of_growth_functions M₀ C)

structure ParameterFamilyControl : Prop where
  finite_index_extension_property : geometric_height_condition
  number_field_prime_1 : torus_retraction_condition
  number_field_geometry : geometric_degree_condition
  derivation_constants_2 : arithmetic_geometry_condition_30
  arithmetic_geometry_property_1 : height_one_prime_extension_condition_1
  integral_matrix_property_3 : theta_coordinate_finite_sum_condition
  clear : chart_good_locus
  arithmetic_geometry_criterion_1 : arithmetic_geometry_condition_5
  geometric_polynomial_criterion_1 : arithmetic_scheme_bound_1
  integrality_of_number_field_condition : chart_good_locus → arithmetic_scheme_lifting_condition
  denominator : theta_coordinate_finite_sum_condition → chart_good_locus → arithmetic_scheme_bound_1 → arithmetic_scheme_lifting_condition → number_field_extension_condition
  genericPoint : FieldTuple
  subset_chains : geometric_height_condition → torus_retraction_condition → geometric_degree_condition → arithmetic_geometry_condition_30 → height_one_prime_extension_condition_1 → arithmetic_geometry_condition_5 → number_field_extension_condition →
    FieldTuple → separated_basis_arithmetic_scheme_condition

theorem ParameterFamilyControl.integer_ring_of_bounds (P : ParameterFamilyControl) : separated_basis_arithmetic_scheme_condition :=
  P.subset_chains P.finite_index_extension_property P.number_field_prime_1 P.number_field_geometry P.derivation_constants_2 P.arithmetic_geometry_property_1 P.arithmetic_geometry_criterion_1
    (P.denominator P.integral_matrix_property_3 P.clear P.geometric_polynomial_criterion_1 (P.integrality_of_number_field_condition P.clear)) P.genericPoint

end NumberFieldEmbeddings_1.RelativeForm_1
