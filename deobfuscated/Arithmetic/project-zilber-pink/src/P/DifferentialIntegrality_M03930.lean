import P.PeriodUniformization_M86938

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
open scoped Classical

def analytic_chart_condition_5 : Prop := ∀ (n : ℕ) (f : ℂ → ℂ) (r η M : ℝ), DifferentiableOn ℂ f (Metric.ball 0 1) → 0 < r → r ≤ 1 →
  (∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f s‖ ≤ M) → (∀ s ∈ Metric.ball (0 : ℂ) r, ‖f s‖ ≤ η) →
    ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖f q‖ ≤ 2 * η / r ^ n + M / 2 ^ n
def integral_derivative_condition_1 : Prop := local_section_map_property fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, polynomial_family_relation D (D.norm_kronecker_eq_mul 3) k₀ u₀ ∧ (∀ y ∈ D.X, isi_100 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, Sig_100 D Γ Y → AffineLieMorphism D B (t i) l → FilteredRationalSection D Γ l k f → (∃ C', ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (isi_100 D k f '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) C → ∃ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * isi_100 D (k₀ + k) (u₀ * f) y)
def differential_integral_condition_5 : Prop := ∀ (e : ℕ) (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (ψ : L) (δ a K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → (∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ,
    b ≠ 0 ∧ ∑ i, j (b i) * ψ⁻¹ ^ (i : ℕ) = 0) → I ≤ MvPolynomial.homogeneousSubmodule _ ℂ K →
  (K - a + e).choose e < Module.finrank ℂ I → (∀ P ∈ I, j.IsIntegralElem (j P * ψ ^ (δ * a))) → j.IsIntegralElem ψ
def intertwining_and_projection_identities : Prop := ∀ D₀ D ι N X, valuative_differential_condition D₀ → valuative_differential_condition D → bounded_presentation_embedding D₀ D ι N X → (∀ h_loc_16306 ∈ matrix_sequence_congruence D₀, ∃ ω ∈ matrix_sequence_congruence D, ι * h_loc_16306 = ω * ι) ∧
  ∃ (d : ℕ) (ε : Fin d → transform_compatible D.n ℝ) (P : Fin d → transform_compatible D₀.n ℝ) (π : Fin d → Matrix (Fin D₀.n) (Fin D.n) ℝ), ∑ v, ε v = 1 ∧
    Submodule.span ℝ (Set.range ε) = Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D) ∧
    Submodule.span ℝ (Set.range P) = Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D₀) ∧ ∀ v, P v ≠ 0 ∧ ε v * ε v = ε v ∧ P v * P v = P v ∧
      (∀ w, (v ≠ w → ε v * ε w = 0) ∧ (P v ≠ P w → P v * P w = 0)) ∧ π v * exists_positive_trace_ratio ι = P v ∧ ε v * exists_positive_trace_ratio ι * π v = ε v ∧ π v * ε v = π v ∧
      (Finset.univ.filter fun w => P w * P v ≠ 0).card * D₀.n = D.n ∧ (ε v * exists_positive_trace_ratio ι)ᵀ * scaled_mul_mem_filtration D.L ℝ * exists_positive_trace_ratio ι = (P v)ᵀ * scaled_mul_mem_filtration D₀.L ℝ
def integral_derivative_bound_2 : Prop := ∀ D₀ D ι N X (t₀ : Fin 2 → transform_compatible D₀.n ℚ), valuative_differential_condition D₀ → valuative_differential_condition D → bounded_presentation_embedding D₀ D ι N X →
  (∀ i, ∀ ω ∈ matrix_sequence_congruence D₀, ω * t₀ i = t₀ i * ω) → ∃ t, determinant_product_equations D ι t₀ t
def integral_differentiability_condition : Prop := local_section_map_property fun c D X y t => ContainsSpecialLinear_1 D ∧ WronskianValuationBounds D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, aeval_eq_zero_iff_of_prime_relation (t i) v = -v) → v = 0) ∧
  ∀ i, D.OrderedFamilyIso D (t i) ∧ t i * t i = 1 ∧ aeval_eq_zero_iff_of_prime_relation (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (complex_coordinate_condition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, AffineLieMorphism D B (t i) l → D.OrderedFamilyIso D l ∧ l * l = 1 ∧ rational_matrix_bound_2 ((X + B + 2) ^ c) l
def differential_integrality_condition_3 : Prop := valuation_derivation_principle fun c D X => ∀ B α y T, D.OrderedFamilyIso D α → rational_matrix_bound_2 B α → differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over α) ∧ D.OrderedFamilyIso D α⁻¹ ∧ rational_matrix_bound_2 ((X + B + 2) ^ c) α⁻¹ ∧
  (WronskianValuationBounds D T y → WronskianValuationBounds D ((X + B + T + 2) ^ c) (aeval_eq_zero_iff_of_prime_relation α y)) ∧ (GermExpressionBound D T y → GermExpressionBound D ((X + B + T + 2) ^ c) (aeval_eq_zero_iff_of_prime_relation α y)) ∧
    (B = 1 → rational_matrix_bound_2 1 α⁻¹ → (WronskianValuationBounds D T y → WronskianValuationBounds D T (aeval_eq_zero_iff_of_prime_relation α y)) ∧ (GermExpressionBound D T y → GermExpressionBound D T (aeval_eq_zero_iff_of_prime_relation α y)))
def differential_integrality_1 : Prop := ∀ (D : IsHypersurfacePresentation) Γ Y w (κ : Type) [Fintype κ] (z : complex_coordinate_condition D.n ℝ → κ → ℂ), valuative_differential_condition D → Sig_100 D Γ Y → 0 < w →
  (∀ i, FilteredRationalSection D Γ 1 w (z · i)) → (∀ k f, D.OrthogonalTripotentDecomposition 3 (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) →
    (∃ I : Fin (differential_anticommutes_with_action D + 1) → κ, compatible_level_coordinates D.X fun y => z y ∘ I) ∧ ∀ Γ' Y' k f, Sig_100 D Γ' Y' → FilteredRationalSection D Γ' 1 (w * k) f → Int D.X Set.univ k f z
def filtered_section_integrality : Prop := ∀ (D : IsHypersurfacePresentation) M w r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.OrthogonalTripotentDecomposition M w (z · i)) →
  (∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → ∃ A : Matrix (Fin (differential_anticommutes_with_action D + 1)) (Fin r) ℂ,
    compatible_level_coordinates D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, Sig_100 D Γ Y → FilteredRationalSection D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x

end finite_scale_index.is_adjoint_weight_basis
