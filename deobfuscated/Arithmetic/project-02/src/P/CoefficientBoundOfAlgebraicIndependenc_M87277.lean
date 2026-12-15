import P.GradedCoefficientSystem_M40050

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module uniform_ideal_estimate
open scoped NNReal Classical

set_option linter.unusedVariables false

section CMFieldProperties_1
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def exists_uniform_section_coefficients {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : Place_1 Ω F) : ℝ≥0 :=
  b (x.val (M.gen X (M.sp x) * X.D x.exists_bounded_homogeneous_reduction))

structure WeightedLocalCoefficientBound (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : Place_1 Ω F) (μ : ℝ≥0) : Prop where
  upper : ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ X.R n 0, x.finrank_le_sum_local_contributions (j - n * X.K x) q →
    b (eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x j q) * μ ^ (n + j) ≤ frame_valuation X n b q
  unit : ∃ s ∈ X.R 3 0, frame_valuation X 3 b s ≤ 1 ∧ b (eval_two_relation_of_algebraic_coefficients X 3 x.exists_bounded_homogeneous_reduction x 0 s) * μ ^ 3 = 1

def place_weight_condition_1 {t : Ω} (C : witt_homogeneous_certificate L F t) (x : Place_1 Ω F) (h : ℝ) : Prop :=
  ∃ μ : AbsoluteValueExtensionPoint L t → ℝ≥0, (∀ b, WeightedLocalCoefficientBound C.X b.1 x (μ b)) ∧ Isn_100 (fun b => eta_100 (μ b)) ∧ h = mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (μ b)

def coefficient_bound_of_algebraic_independence {t : Ω} (C : witt_homogeneous_certificate L F t) (n : ℤ) (E : CartierDivisor Ω F) : ℝ := weighted_subspace_height (C.ν n) (C.X.R n (-E))

end CMFieldProperties_1

def AnalyticCoordinateData : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => ∀ x : Place_1 Ω F, ∀ n ≥ (1 : ℤ), ∀ j : ℕ,
  ∀ q ∈ X.R n 0, x.finrank_le_sum_local_contributions (j - n * X.K x) q → b (eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x j q) * exists_uniform_section_coefficients M X b x ^ (n + j) ≤ frame_valuation X n b q

def submodule_valuation_condition_2 : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L), S.valuative_submodule_condition → ∀ β : S.monodromy_comparison_condition,
  ∃ y ∈ S.FilteredRationalSection 3 0, y β.1 ≠ 0 ∧ β.2.valuation_pow_degree_le_of_total_degree_le (y β.1 * S.gen β ^ 3) = 0

def valued_submodule_condition_2 : Prop := local_section_principle fun L Ω F _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ x : Place_1 Ω F,
  ∃ s ∈ X.R 3 0, frame_valuation X 3 b s ≤ 1 ∧ b (eval_two_relation_of_algebraic_coefficients X 3 x.exists_bounded_homogeneous_reduction x 0 s) * exists_uniform_section_coefficients M X b x ^ 3 = 1

def meromorphic_derivative_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) (l : V →ₗ[Ω] Ω)
    (φ : AbsoluteValueExtensionPoint L t → ℝ≥0), is_bounded_subspace ν W → (∃ v ∈ W, l v ≠ 0) → (∀ b, φ b ≠ 0) →
    ((∀ b, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) ∧ ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
      Isn_100 fun b => eta_100 (φ b)) ∧
    (Isn_100 (fun b => eta_100 (φ b)) →
      ((∀ b, ∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) →
        weighted_subspace_height ν W - weighted_subspace_height ν (W ⊓ LinearMap.ker l) ≤ mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (φ b)) ∧
      ((∀ b, ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
        (mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (φ b)) ≤ weighted_subspace_height ν W - weighted_subspace_height ν (W ⊓ LinearMap.ker l)))

def subspace_and_line_norm_bounds : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ), is_bounded_subspace ν W →
    weighted_subspace_height ν (⊥ : Submodule Ω V) = 0 ∧ (∀ a', a ≤ a' → subspace_norm_bound ν W a → subspace_norm_bound ν W a') ∧
    (∀ W' ≤ W, finrank Ω W = finrank Ω W' + 1 → subspace_norm_bound ν W' a → -a ≤ weighted_subspace_height ν W - weighted_subspace_height ν W' → subspace_norm_bound ν W a) ∧
    ∀ v ∈ W, v ≠ 0 → subspace_norm_bound ν (Ω ∙ v) (-bivariate_polynomial_size ν v)

def valued_submodule_property : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ x, ∃ h, place_weight_condition_1 C x h

def submodule_valuation_bound_1 : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ x h, place_weight_condition_1 C x h → ∀ n ≥ (2 : ℤ), ∀ j : ℕ,
  C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
    coefficient_bound_of_algebraic_independence C n (Finsupp.single x (j : ℤ)) - coefficient_bound_of_algebraic_independence C n (Finsupp.single x ((j : ℤ) + 1)) ≤ (n + j) * h

def number_field_absolute_value_bound_2 : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ x h, place_weight_condition_1 C x h → ∀ E ≥ (0 : CartierDivisor Ω F),
  ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ coefficient_bound_of_algebraic_independence C n E - coefficient_bound_of_algebraic_independence C n (E + Finsupp.single x 1)

def submodule_valuation_comparison : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ x h, place_weight_condition_1 C x h → h ≤ 0 →
  C.mem_level_three_of_related ≤ 4 * prime_matrix_condition_of_siegel_geometry Ω F * (prime_matrix_condition_of_siegel_geometry Ω F - 1) * h

def complex_period_condition : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, place_weight_condition_1 C x h → η ≤ h) →
  ∀ E ≥ (0 : CartierDivisor Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * E.finrank_adjoin_le_card_of_galois_labels * η - c ≤ coefficient_bound_of_algebraic_independence C n 0 - coefficient_bound_of_algebraic_independence C n E ∧
    (0 ≤ η → ∀ a ≥ c, subspace_norm_bound (C.ν n) (C.X.R n (-E)) a → subspace_norm_bound (C.ν n) (C.X.R n 0) a)

def valued_submodule_criterion : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∃ E ≥ (0 : CartierDivisor Ω F), E.finrank_adjoin_le_card_of_galois_labels = c * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) ∧ ∀ n ≥ (2 : ℤ),
    coefficient_bound_of_algebraic_independence C n 0 + (2 * n - 1) * (prime_matrix_condition_of_siegel_geometry Ω F - 1) * bivariate_polynomial_size (C.ν c) s ≤ coefficient_bound_of_algebraic_independence C (c + n) E ∧
    ∀ a, subspace_norm_bound (C.ν n) (C.X.R n 0) a → subspace_norm_bound (C.ν (c + n)) (C.X.R (c + n) (-E)) (a - bivariate_polynomial_size (C.ν c) s)

def arithmetic_growth_condition : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, place_weight_condition_1 C x h → η ≤ h) →
  ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 → (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * (bivariate_polynomial_size (C.ν c) s + c * η) ≤ c * C.mem_level_three_of_related

def bounded_embedding_set : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∃ s ∈ C.X.R c 0, s ≠ 0 ∧
  C.la + c * (c - 1) / 2 * C.mem_level_three_of_related ≤ (2 * c - 1) * (prime_matrix_condition_of_siegel_geometry Ω F - 1) * (bivariate_polynomial_size (C.ν c) s + 1)

def valued_submodule_condition : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => 0 ≤ C.mem_level_three_of_related ∧ ∀ x h, place_weight_condition_1 C x h → 0 ≤ h

def subspace_norm_affine_bound : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C =>
  ∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), subspace_norm_bound (C.ν n) (C.X.R n 0) (ε * n + c)

def valued_submodule_condition_5 : Prop := Bou_101 → GaussSumFactorizationData → DifferentialExactness → local_expansion_and_residue_laws → matrix_integrality_condition_2 → integral_matrix_condition_1 → AnalyticCoordinateData
def valued_submodule_condition_1 : Prop := Bou_101 → GaussSumFactorizationData → submodule_valuation_condition_2
def valued_submodule_bound : Prop := Bou_101 → GaussSumFactorizationData → DifferentialExactness → local_expansion_and_residue_laws → prime_distribution_condition_1 → submodule_valuation_condition_2 → valued_submodule_condition_2
def analytic_regularity_condition_2 : Prop := ValuationNormMeanHypotheses → meromorphic_derivative_condition
def valuation_span_condition_1 : Prop := ValuationNormMeanHypotheses → subspace_and_line_norm_bounds
def valued_submodule_condition_6 : Prop := Bou_101 → ValuationNormMeanHypotheses → exists_integral_projective_local_section → differential_exactness_valuation_condition → local_expansion_and_residue_laws → AnalyticCoordinateData → valued_submodule_condition_2 →
  meromorphic_derivative_condition → valued_submodule_property
def valued_span_condition : Prop := Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → local_expansion_and_residue_laws → meromorphic_derivative_condition → submodule_valuation_bound_1
def relative_abc_fixed_degree_reduction : Prop := Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → local_expansion_and_residue_laws → meromorphic_derivative_condition → number_field_absolute_value_bound_2
def valuation_lattice_condition : Prop := Bou_101 → differential_exactness_valuation_condition → differential_exactness_valuation_condition_1 → subspace_and_line_norm_bounds → submodule_valuation_bound_1 → submodule_valuation_comparison
def complex_period_predicate : Prop := Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → subspace_and_line_norm_bounds → valued_submodule_property → number_field_absolute_value_bound_2 → complex_period_condition
def valued_submodule_condition_3 : Prop := Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → subspace_and_line_norm_bounds → valued_submodule_criterion
def arithmetic_growth_of_local_bounds : Prop := differential_exactness_valuation_condition_1 → complex_period_condition → valued_submodule_criterion → arithmetic_growth_condition
def bounded_embedding_set_of_rank_conditions : Prop := Bou_101 → ValuationNormMeanHypotheses → differential_exactness_valuation_condition → differential_exactness_valuation_condition_1 → bounded_embedding_set
def valued_submodule_condition_8 : Prop := submodule_valuation_comparison → arithmetic_growth_condition → bounded_embedding_set → valued_submodule_condition
def valuation_space_condition : Prop := ValuationNormMeanHypotheses → differential_exactness_valuation_condition → subspace_and_line_norm_bounds → complex_period_condition → valued_submodule_criterion → bounded_embedding_set → valued_submodule_condition → subspace_norm_affine_bound
def skolem_bound_condition : Prop := ValuationNormMeanHypotheses → differential_exactness_valuation_condition_1 → arithmetic_growth_condition → valued_submodule_condition → subspace_norm_affine_bound → Positivity_1

end w_arith.IntermediateFieldIndependence_2.Height
