import P.PolynomialAtlasHypotheses_M21913
import P.ValuationNormMeanHypotheses_M70465
import P.DifferentialCoordinateSystem_M76024

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open Module IntermediateField
open scoped NNReal Classical

def universal_witt_condition (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    witt_homogeneous_certificate L F t → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    TrivialPolynomialReduction L t → 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ C : witt_homogeneous_certificate L F t, p L Ω F t C

def local_section_principle (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : FiniteFieldFamily L), AnalyticLocalSection Ω F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    TrivialPolynomialReduction L t → 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F → ∀ (X : Frame Ω F) (b : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S),
      IntegralProjectiveFamily X b.1 M → p L Ω F X b.1 S M

def simultaneous_model_existence_condition : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C =>
  (∀ b, ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M ∧ C.weighted_witt_matrix_condition b M) ∧ uniform_extension_property C.Num_100 ∧
  uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M ∧ ∀ i, IntegralValuationPresentation b.1 (M.v i) C.X.x

def presentation_parameter_condition : Prop := local_section_principle fun _ _ _ _ _ _ _ _ _ _ _ S _ => S.LocalSiegelChart

def compatible_valuation_reductions_exist : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
  TrivialPolynomialReduction L t → ∀ (b : AbsoluteValueExtensionPoint L t) (w : Valuation F ℝ≥0) (z : F), IntegralValuationPresentation b.1 w z → (∀ f, ∃ c, w f = b.1 c) ∧
    (∀ a : Derivation ℤ F F, (∀ c, w (a (algebraMap Ω F c)) ≤ b.1 c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f) ∧
    (∀ W : Submodule Ω F, Module.Finite Ω W → PeriodPairCorrespondence b.1 w W) ∧
    ∃ (S : FiniteFieldFamily L) (V : ResidueValuationFamily F S), CompatibleValuationReductions b.1 V ∧ ∀ i, V.v i = w ∧ V.z i = z

def exists_integral_projective_local_section : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ _ C =>
  ∀ b, ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M ∧ S.valuative_submodule_condition ∧ C.weighted_witt_matrix_condition b M

def binary_polynomial_rational_region : Prop := local_section_principle fun _ _ _ _ _ _ _ _ _ X b S M => S.valuative_submodule_condition → ∀ β ∈ S.level_seven_fiber_relations, ∀ η > 0,
  ∃ m x y c A, LocalValuationSizeBounds X b M β η m x y c A

def DifferentialExactness : Prop := local_section_principle fun L Ω _ _ _ _ _ _ _ X b S M =>
  (∀ i f, M.v i f ≤ 1 → M.cusp_norm_bounds X 1 (X.D f) i = (S.X i).D (M.red i f)) ∧
  (∀ β x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (M.gen X β) = X.K x) ∧
  (∀ β, M.complex_differentiable_iff_antilinear_zero X (-1) β.1 (M.gen X β) = 1 ∧ M.complex_differentiable_iff_antilinear_zero X (-1) (S.adj_100 β).1 (M.gen X β) = 1 ∧
    β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X (-1) (M.gen X β) β.1 / S.gen β) = 0) ∧
  (∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, frame_valuation X n b q = Finset.univ.sup fun i => M.complex_differentiable_iff_antilinear_zero X n i q) ∧
  (∀ (n : ℤ) (E : CartierDivisor Ω _), (∀ x, E x ≠ 0 → M.sp x ∉ S.filtration_data_of_injective_cast) →
    (∀ q ∈ X.R n E, (∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) → M.cusp_norm_bounds X n q ∈ S.FilteredRationalSection n (M.push E)) ∧
    (finrank L (S.FilteredRationalSection n (M.push E)) ≤ finrank Ω (X.R n E) →
      ∀ y ∈ S.FilteredRationalSection n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) ∧ M.cusp_norm_bounds X n q = y))

def intermediate_valuation_condition_4 : Prop := ∀ (L : Type) [Field L] (S : FiniteFieldFamily L) (n : ℤ) (E : ∀ i, CartierDivisor L (S.K i)) (T : Set S.ι),
  (∀ β ∈ S.filtration_data_of_injective_cast, E β.1 β.2 = 0) → (∀ i ∈ T, S.d i = 0 ∧ prime_matrix_condition_of_siegel_geometry L (S.K i) = 0 ∧ 0 ≤ (E i).finrank_adjoin_le_card_of_galois_labels) →
  (∀ β ∈ S.filtration_data_of_injective_cast, β.1 ∈ T → (S.adj_100 β).1 ∉ T) → (∀ i ∉ T, 0 < (n - 1) * S.d i + (E i).finrank_adjoin_le_card_of_galois_labels) →
    Module.Finite L (S.FilteredRationalSection n E) ∧ 2 * (finrank L (S.FilteredRationalSection n E) : ℤ) = ∑ i, ((2 * n - 1) * S.d i + 2 * (E i).finrank_adjoin_le_card_of_galois_labels)

def differential_exactness_valuation_condition : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (2 : ℤ),
  is_bounded_subspace (C.ν n) (C.X.R n 0) ∧ is_bounded_subspace (C.hat n) (C.X.R n 0) ∧
  (∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ LinearIndependent Ω e ∧
    (∀ γ i, C.ρ γ (e i) = e i) ∧ is_adapted_family C.N (C.ν n) e ∧ is_adapted_family C.N (C.hat n) e) ∧
  (∀ b, ∀ q ∈ C.X.R n 0, C.ν n b q ≤ C.hat n b q ∧
    ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c)) ∧
  ∀ n' ≥ (2 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0,
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q' ∧ C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def binary_polynomial_value_condition : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F),
  (∀ (d : Derivation ℤ Ω Ω) (f : F), ∃! a : Derivation ℤ F F, CompatibleReductionLift d a ∧ a X.x = f) ∧
  ∃ θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω, (∀ d a, CompatibleReductionLift d a → ∀ q : X.R 2 0, translated_coordinate_estimate X a q = θ d q) ∧
    (∀ d, θ d = 0 ↔ ∃ a, CompatibleReductionLift d a ∧ ∀ P : Place_1 Ω F, P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)) ∧
    (admissible_valuation_frame X → ∀ y : Place_1 Ω F, ∃ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), CompatibleReductionLift d a ∧ y.valuation_pow_degree_le_of_total_degree_le (a y.exists_bounded_homogeneous_reduction) = -1 ∧
      ∀ P : Place_1 Ω F, P ≠ y → P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction)) ∧
    ∀ (j : F ≃+* F) (σ : Ω ≃+* Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ d d' : Derivation ℤ Ω Ω,
      (∀ c, d' (σ c) = σ (d c)) → ∀ q q' : X.R 2 0, q'.1 = j q.1 * X.D (j X.x) ^ 2 → θ d' q' = σ (θ d q)

def boundary_flag_growth_condition : Prop := universal_witt_condition fun L Ω _ _ _ _ _ _ _ _ C => ∀ b (d : Derivation ℤ Ω Ω) a, CompatibleReductionLift d a →
  ((∀ c, b.1 (d c) ≤ b.1 c) ∨
    (C.Num_100 b ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (d c) ≤ 1)) →
    ∀ q ∈ C.X.R 2 0, b.1 (translated_coordinate_estimate C.X a q) ≤ C.ν 2 b q

def polynomial_pair_condition_1 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (b : AbsoluteValueExtensionPoint L t) (d : Derivation ℤ Ω Ω) (u : Ω), (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
    u ≠ 0 → b.1 u < 1 → b.1 (d u) ≤ b.1 u → (∀ c, b.1 (d c) ≤ b.1 c) ∧
      ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → ∀ c, c ≠ 0 →
        ∃ ρ : ℚ, eta_100 (b.1 c) = ρ * eta_100 (b.1 u) ∧ b.1 (d c / c - ρ) < 1)

def differential_exactness_valuation_condition_1 : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C =>
  Isn_100 (fun b : AbsoluteValueExtensionPoint L t => delta L C.X b.1) ∧
  (∀ (b : AbsoluteValueExtensionPoint L t) (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M → S.valuative_submodule_condition → delta L C.X b.1 = M.lie_word_functional_of_graph_condition) ∧
  ∀ n ≥ (2 : ℤ), weighted_subspace_height (C.ν n) (C.X.R n 0) = C.la + n * (n - 1) / 2 * C.mem_level_three_of_related

def Positivity_1 : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => 0 ≤ C.mem_level_three_of_related ∧ 0 ≤ C.differential_anticommutes_with_action ∧
  (∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), subspace_norm_bound (C.ν n) (C.X.R n 0) (ε * n + c)) ∧
  ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, q ≠ 0 → (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * bivariate_polynomial_size (C.ν n) q ≤ n * C.mem_level_three_of_related

def frame_valuation_bound_1 (L : Type) {Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F)
    (b : Valuation Ω ℝ≥0) (p : ℝ) : Prop := ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily X b M ∧ S.valuative_submodule_condition ∧
  ((∃ τ : S.monodromy_comparison_condition → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.level_seven_fiber_relations with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.level_seven_fiber_relations, (2 * τ β - τ β ^ 2) * M.value_direct_sum_ge_log_card β / 2) ∨
  ∃ β ∈ S.level_seven_fiber_relations, prime_matrix_condition_of_siegel_geometry L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * M.value_direct_sum_ge_log_card β)

def ApproximateInvariantBounds : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => 10 ^ 12 ≤ prime_matrix_condition_of_siegel_geometry Ω F → admissible_valuation_frame C.X →
  ∀ p : AbsoluteValueExtensionPoint L t → ℝ, Isn_100 p → (∀ b, frame_valuation_bound_1 L C.X b.1 (p b)) → mul_volume_ball_le_lintegral_of_circle_average p ≤ (1 + 1 / 1000) * C.mem_level_three_of_related + C.differential_anticommutes_with_action / 1000

structure WittDerivationComparison {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} (C : witt_homogeneous_certificate L F t)
    {r : ℕ} (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω) (a₀ : Derivation ℤ F F)
    (a : Fin r → Derivation ℤ F F) : Prop where
  card : r + 4 = 3 * prime_matrix_condition_of_siegel_geometry Ω F
  map_of_equiv_add_smul : d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0
  exi_116 : ∀ i, d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c'
  lift : CompatibleReductionLift d₀ a₀ ∧ ∀ i, CompatibleReductionLift (d i) (a i)
  inj : ∀ q ∈ C.X.R 2 0, translated_coordinate_estimate C.X a₀ q = 0 → (∀ i, translated_coordinate_estimate C.X (a i) q = 0) → q = 0

def IterateUpperBound.analytic_growth_of_local_bounds {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : IterateUpperBound L t) : ℝ :=
  mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => 1 - b.exists_adjoin_coeffs_of_valuation_cover N) - 2

def Count_1 : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ prime_matrix_condition_of_siegel_geometry Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, WittDerivationComparison C d₀ d a₀ a → 0 ≤ C.N.analytic_growth_of_local_bounds ∧ C.mem_level_three_of_related ≤ 20 * C.N.analytic_growth_of_local_bounds ∧
    -(10 ^ 18 * C.N.analytic_growth_of_local_bounds) ≤ weighted_subspace_height (C.hat 2) (.span Ω {q | q ∈ C.X.R 2 0 ∧ translated_coordinate_estimate C.X a₀ q = 0}) ∧
    ∀ b i, ∀ q ∈ C.X.R 2 0, translated_coordinate_estimate C.X a₀ q = 0 → b.1 (translated_coordinate_estimate C.X (a i) q) ≤ C.ν 2 b q

def Core : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => 10 ^ 20 ≤ prime_matrix_condition_of_siegel_geometry Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, WittDerivationComparison C d₀ d a₀ a →
  (∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ c ∈ C.N.1, σ c = c) →
    prime_matrix_condition_of_siegel_geometry Ω F ≤ 10 ^ 30 * finrank L⟮t⟯ C.N.1

def derivation_scalar_integrality : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], DifferentialCoordinateSystem Ω F g →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    TrivialPolynomialReduction L t → ∀ (N : IterateUpperBound L t) (φ : derivation_vanishes_on_generated_field Ω F →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

end w_arith.IntermediateFieldIndependence_2
