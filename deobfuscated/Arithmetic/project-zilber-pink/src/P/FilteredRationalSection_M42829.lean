import P.ArithmeticCompatibility_M34877
import P.SumMulMapSubSum_M53372

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial Filter Topology
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform is_semisimple_ad_of_commuting is_admissible_complex_matrix)
open PolynomialMatrix_4 (CommonFormallyEtaleHypersurfaceChart E ContainsSpecialLinear_1)
open finite_scale_index.analytic_on_complex_ball (sum_100 local_parameter)

def lift_radius {g r : ℕ} (T : WittCoordinateLift (g + r)) : ℝ := ((is_admissible_matrix.local_component_lifting T).map im).det
structure SiegelTransformationBounds (g r M a b : ℕ) : Prop where
  law : 0 < a ∧ ∀ β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, is_admissible_matrix.laurent_series_compatible β ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∃ s : ℂ, co M (SiegelGeometry.arithmeticAction_1 β.1 T) = s • co M T ∧
    s ^ (2 * a) = (SiegelGeometry.den β.1 T).det ^ a
  low : ∃ C : ℝ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, 1 ≤ C * (‖co M T‖ ^ 4 * lift_radius T)
  scaled_span_pow_mul_mem : ∀ T₁ ∈ theta_coordinate_value_pow_four_transform g r, ∃ k ≤ b, ∃ h : MvPolynomial (is_admissible_complex_matrix g r M) ℂ, h.IsHomogeneous k ∧ eval (co M T₁) h ≠ 0 ∧ ∃ C : ℝ,
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ i j, Real.exp |(is_semisimple_ad_of_commuting T i j).im| * ‖eval (co M T) h‖ ≤ C * ‖co M T‖ ^ k
  filtered_independent_frame : ∀ T₁ ∈ theta_coordinate_value_pow_four_transform g r, ∃ U : Finset (SiegelGeometry.FiniteRelationWitnesses g M), U.card ≤ b ∧ ∏ c ∈ U, co M T₁ (none, c) ≠ 0 ∧ ∀ (m : ℕ) (A : ℝ), ∃ C : ℝ,
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ A) → (‖∏ c ∈ U, co M T (none, c)‖ * ‖co M T‖ ^ m) ^ 4 * lift_radius T ^ (U.card + m) ≤ C
structure FilteredRationalSection (D : IsHypersurfacePresentation) {κ : Type} [Fintype κ] (t : complex_coordinate_condition D.n ℝ → κ → ℂ) (Λ : Set (matrix_transformation_group D.n)) (a j b : ℕ) (𝒥 : complex_coordinate_condition D.n ℝ → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : 0 < a ∧ 0 < j ∧ D.DifferentiablePointGerm 𝒥 ∧ ∀ i, D.DifferentiablePointGerm (t · i)
  law : ∀ δ ∈ Λ, finite_scale_index.real_matrix_condition D.L D.y₀ δ ∧ ∀ y ∈ D.X, ∃ s : ℂ, t (arithmeticAction_1 δ y) = s • t y ∧ s ^ a * 𝒥 (arithmeticAction_1 δ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ) y ^ j * 𝒥 y
  low : ∃ C : ℝ, ∀ y ∈ D.X, 1 ≤ C * (‖t y‖ ^ (2 * a) * (‖𝒥 y‖ ^ 2 * sum_100 D y ^ j))
  filtered_independent_frame : ∀ y₁ ∈ D.X, ∃ k ≤ b, ∃ h : MvPolynomial κ ℂ, h.IsHomogeneous k ∧ eval (t y₁) h ≠ 0 ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ y ∈ D.X,
    (‖eval (t y) h‖ * ‖t y‖ ^ m) ^ (2 * a) * (‖𝒥 y‖ ^ 2 * sum_100 D y ^ j) ^ (k + m) ≤ C
section
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
structure DeterminantSemiInvariant (q : ℕ) (s : MvPolynomial (Fin n × Fin (mollify_support_and_fderiv D μ₀)) ℂ) : Prop where
  le : 0 < q ∧ q ≤ r + 1
  wt : ∀ (F : Matrix _ _ ℂ) (u : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ), sum_mul_map_sub_sum s (F * u) = u.det ^ q * sum_mul_map_sub_sum s F
  ne : ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → sum_mul_map_sub_sum s (of F) ≠ 0
  law : ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → ∀ (γ : matrix_transformation_group n) (β : SiegelGeometry.GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n), is_admissible_matrix.laurent_series_compatible β → finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ →
    e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelGeometry.exists_derivation_over_algebraic_extension β.1 = SiegelGeometry.exists_derivation_over_algebraic_extension β.1 * e.ρ x) →
    ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = aeval_preserves_congruence β δ (e.σ μ') ∧
      sum_mul_map_sub_sum s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (SiegelGeometry.den β.1 (e.σ μ').1).det * B.D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter B.D δ) (e.σ μ').2 ^ q = sum_mul_map_sub_sum s (of F)
  idx : ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → ∀ t ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2, sum_mul_map_sub_sum s ((1 + ad D.L ℂ t)ᵀ * of F) = sum_mul_map_sub_sum s (of F)
  nm : ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → ∀ a, real_matrix_condition D μ₀ a → ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, μ = a.map ofReal *ᵥ μ' →
    ‖sum_mul_map_sub_sum s ((a.map ofReal)ᵀ * of F)‖ ^ 2 * (lift_radius (e.σ μ').1 * sum_100 B.D (e.σ μ').2 ^ q) =
      ‖sum_mul_map_sub_sum s (of F)‖ ^ 2 * (lift_radius (e.σ μ).1 * sum_100 B.D (e.σ μ).2 ^ q)
def Lw (M : ℕ) (Λ : Set (matrix_transformation_group B.D.n)) (Γ : Subgroup (matrix_transformation_group n)) : Prop := ∀ γ ∈ Γ, real_matrix_condition D μ₀ (γ.1.map Int.cast) ∧ ∃ β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∃ δ ∈ Λ,
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelGeometry.exists_derivation_over_algebraic_extension β.1 = SiegelGeometry.exists_derivation_over_algebraic_extension β.1 * e.ρ x
def BasePointFreeForms (b : ℕ) : Prop := n ≤ b ∧ r ≤ b ∧ (∀ i p p', PolynomialMethods.HeightAxioms b (e.ρ (Pi.single i 1) p p')) ∧ ∀ t ∈ transfer_invariant_valuation_predicate D.L D.w ℝ 2, ∀ A : ℝ,
  0 ≤ A → (∀ p p', |∑ i, t i * (e.ρ (Pi.single i 1) p p' : ℝ)| ≤ A) → ∀ i, |t i| ≤ b * A
def analytic_on_complex_ball (W : Set (B.P r)) (u : B.P r → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → B.P r) v,
  AnalyticAt ℂ (fun v => smooth_transition_chain_rule (Φ v)) v → (∀ᶠ v in 𝓝 v, Φ v ∈ W) → AnalyticAt ℂ (fun v => u (Φ v)) v
end
def finite_feature_condition {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (k : ℕ) (u : A → ℂ) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ k * u x) ∧ ∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ k
def DifferentialWeierstrassCoordinates (Q : ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (g r : ℕ) (B : PeriodDomainRepresentation g) (𝔲 : is_admissible_matrix.Sub r) (_ : TaggedMatrixPreservation D μ₀ r B 𝔲) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (matrix_transformation_group n) → ℕ → Prop) : Prop :=
  affine_embedding_principle fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (t : _ → κ → ℂ) Λ Γ a a' j b 𝒥, ContainsSpecialLinear_1 b → a ≤ b → a' ≤ b → j ≤ b → BasePointFreeForms e b →
    SiegelTransformationBounds g r M a b → FilteredRationalSection B.D t Λ a' j b 𝒥 → Lw e M Λ Γ → Q n D μ₀ g r B 𝔲 e _ (exists_generators_with_coordinate_ratios (co M) t) Γ b
def matrix_descent_1 : Prop := affine_embedding_principle fun _ _ _ _ _ _ _ e => ∃ q s, DeterminantSemiInvariant e q s
def analytic_locus_condition : Prop := ∀ g M r R, differentiable_function_integral_estimate.Ari_100 9 g M → differentiable_function_integral_estimate.rep_top_eq_smul g r M R → ∃ a ≤ E 1 R, SiegelTransformationBounds g r M a (E 1 R)
def polynomial_atlas_analytic_regularity : Prop := derivation_tower_condition fun _ _ _ _ _ B _ _ g' τ M R => ∃ a ≤ E 1 (R + M), ∃ j ≤ E 1 (R + M), ∃ 𝒥,
  FilteredRationalSection B.D (fun y => SiegelGeometry.number_field_evaluation_estimate M (τ y)) {δ | ∃ δ' ∈ SiegelGeometry.trace_span_of_paired_scalars g' M, PolynomialMethods.B.ComplexPeriodPresentation τ δ δ'} a j (E 1 (R + M)) 𝒥 ∧ ∀ y ∈ B.D.X, τ y ∈ SiegelGeometry.exi_130 g'
def base_point_free_affine_embedding_principle : Prop := affine_embedding_principle fun _ _ _ _ _ _ _ e => ∀ R, matrix_transform_bound e R → BasePointFreeForms e (E 3 R)
def theta_zero_locus_weight_bound : Prop := DifferentialWeierstrassCoordinates fun _ D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ (P : MvPolynomial κ ℂ), CommonFormallyEtaleHypersurfaceChart Set.univ δ P →
  CutOutInWeight_1 D.box_parametrization_bot μ₀ Γ (E 2 (δ + b)) {μ ∈ prime_quotient_substitution_relations D μ₀ | eval (Θ (e.σ μ)) P = 0}
def DynamicalSetting_1 : Prop := DifferentialWeierstrassCoordinates fun _ D μ₀ _ _ _ _ e _ _ Θ Γ b =>
  (∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, HomogeneousEliminationData (Θ (e.σ μ)) (Θ (e.σ μ')) → ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) →
  ∀ δ, ∀ F ∈ bounded_degree_functions_1 D.box_parametrization_bot μ₀ Γ δ, ∀ μ₁ ∈ prime_quotient_substitution_relations D μ₀, F μ₁ ≠ 0 → ∃ k u, 0 < k ∧ k ≤ E 1 (δ + b) ∧ analytic_on_complex_ball (e.σ '' prime_quotient_substitution_relations D μ₀) u ∧
    finite_feature_condition (e.σ '' prime_quotient_substitution_relations D μ₀) Θ k u ∧ u (e.σ μ₁) ≠ 0 ∧ ∀ μ ∈ prime_quotient_substitution_relations D μ₀, F μ = 0 → u (e.σ μ) = 0
def integer_polynomial_root_and_separation_bounds : Prop := ∀ g r M (B : PeriodDomainRepresentation g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) c h_arg_1246 h_arg_1630 𝒯 (l : B.L r) x Δ k u, 0 < M → 3 ∣ M →
  is_admissible_matrix.Num_100 g M c h_arg_1246 → B.D.Base M θ h_arg_1630 → SiegelGeometry.F.ProjectiveImageCriterion (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒯 → lie_subspace_compatible l x →
  SiegelGeometry.F.matrix_domain_condition (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) → PolynomialMethods.B.EquivariantFiltrationFamily (analytic_sequence_of_auxiliary_hypotheses l x) (exists_generators_with_coordinate_ratios (co M) θ) Δ → 0 < k → analytic_on_complex_ball (analytic_sequence_of_auxiliary_hypotheses l x) u →
  finite_feature_condition (analytic_sequence_of_auxiliary_hypotheses l x) (exists_generators_with_coordinate_ratios (co M) θ) k u → ∀ p ∈ analytic_sequence_of_auxiliary_hypotheses l x, u p ≠ 0 → ∃ P, CommonFormallyEtaleHypersurfaceChart Set.univ (Δ * k) P ∧ eval (exists_generators_with_coordinate_ratios (co M) θ p) P ≠ 0 ∧
    ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses l x, u z = 0 → eval (exists_generators_with_coordinate_ratios (co M) θ z) P = 0
def period_comparison_family : Prop := derivation_tower_condition fun _ D μ₀ _ _ _ _ e _ τ _ R => ∃ 𝔥, is_admissible_matrix.SmallRangeSequence 𝔥 (exists_combined_theta_data e τ μ₀) ∧ is_admissible_matrix.PolynomialExpressionBound 𝔥 (E 2 R) ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀) = exists_combined_theta_data e τ '' prime_quotient_substitution_relations D μ₀
def analytic_polynomial_condition_21 : Prop := analytic_locus_condition → polynomial_atlas_analytic_regularity → base_point_free_affine_embedding_principle → theta_zero_locus_weight_bound → ∀ F, PolynomialMethods.GradedFractionGenerators F → valued_subfield_of_arithmetic_compatibility F
def analytic_specialization_condition_2 : Prop := analytic_locus_condition → polynomial_atlas_analytic_regularity → base_point_free_affine_embedding_principle → DynamicalSetting_1 → integer_polynomial_root_and_separation_bounds → period_comparison_family → ∀ F, PolynomialMethods.GradedFractionGenerators F → theta_orbit_separation_of_compatibility F
end ArithmeticAlgebra.DirectSumDecomposition
