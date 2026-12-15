import P.ExistsQuarticDuplicationMatrix_M15016
import P.ExistsEmbeddingTensorRetraction_M94276
import P.ExistsBoundedIntegralVectors_M23370
import P.AnalyticRealEstimate_M06464

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix Filter Metric finite_scale_index.L finite_scale_index.H
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}

open Polynomial in
theorem exists_uniform_hypersurface_exponent (exists_polynomial_relation_of_periodic : analytic_differentiability_condition_2) (separating_coordinates_smul : unlikely_intersection_height_bound) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lo : Z.polynomial_identity_condition_5) (euler_derivation_extension : theta_exponential_bounds) (number_field_property_of_siegel : hypersurface_size_condition_1) (c : HomogeneousConePresentation D)
    (b : D.Base 3 θ 𝒯) : ∃ k : ℕ, ∀ P (c₀ : ℝ), 0 < c₀ → ∀ᶠ k₁ : ℕ in atTop, ∀ y V (B : ℕ) (X : ℝ), D.CompatibleValuationFamily P c₀ y → D.lie_subspace_compatible V y → D.subalgebra_compatibility V B →
      2 ≤ X → B ≤ X → Real.exp (-X) ≤ theta_family_height D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ GeometricallyPrimeLinearPresentation θ V y (D.dyadic_quadratic_valuation_bound V y) (Real.exp (X ^ k₁) ^ k) Y := by
  obtain ⟨k, st⟩ := exists_uniform_cone_exponent c
  obtain ⟨c₁, c₂, eventually_one_le_weighted_norm_sq⟩ := exists_bounded_integral_vectors (D := D) number_field_property_of_siegel
  obtain ⟨w, -, hw⟩ := b.full
  have exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition 3 (w * 1) fun y => θ y i := fun i =>
    (hw 1 _).2 ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, fun y _ => (MvPolynomial.eval_X i).symm⟩
  obtain ⟨-, -, -, -, integral_of_derivation_valuation_bounds⟩ := dyadic_quadratic_valuation_bound D c
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 _ (analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (D := D))
  refine ⟨k, fun P c₀ c0 => ?_⟩
  obtain ⟨𝒞, fin, local_orbit_comparison⟩ := exists_polynomial_relation_of_periodic D P c₀ c0
  obtain ⟨A, hA⟩ := separating_coordinates_smul D P c₀ c0
  obtain ⟨K, hK⟩ := exists_nat_ge A
  refine ((eventually_all_finite fin (p := fun a (k₁ : ℕ) => ∀ y V (B : ℕ) (X : ℝ), y ∈ a.set → D.CompatibleValuationFamily P c₀ y → D.lie_subspace_compatible V y → D.subalgebra_compatibility V B →
    2 ≤ X → B ≤ X → Real.exp (-X) ≤ theta_family_height D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ GeometricallyPrimeLinearPresentation θ V y (D.dyadic_quadratic_valuation_bound V y) (Real.exp (X ^ k₁) ^ k) Y)).2
      fun a _ => ?_).mono fun k₁ h y V B X r => let ⟨a, ha, m⟩ := local_orbit_comparison y r; h a ha y V B X m r
  obtain ⟨E₀, co⟩ := exists_quartic_duplication_matrix (fun i => (integral_of_derivation_valuation_bounds _).1 (b.integral_of_derivation_valuation_bounds i).1) lo Z.PolynomialDifferentials_2.analytic_real_estimate (holds_after_finite_extension.AnalyticContinuation_1.matrix_condition_of_graded_generators lie_norm_bound lie_matrix_norm_bound dyadic_quadratic_valuation_bound) cn b exists_valuation_comparison_family m1 a
  obtain ⟨C₂, C0, exists_square_decomposition_of_quartic⟩ := euler_derivation_extension D κ θ 𝒯 b a
  obtain ⟨e, he⟩ := exists_pow_ge_polynomial (((C (K : ℝ) * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ + (C (K : ℝ) * X ^ 2 + 3) ^ c₁ + (1 + C |E₀|) * (1 + (X + C C₂) * C C₂))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at he
  filter_upwards [eventually_ge_atTop e] with k₁ hk y V B X m r o d log_product_ratio_le_matrix_bound is_degree_bound dp
  replace he := (he X log_product_ratio_le_matrix_bound).trans (pow_le_pow_right₀ (by linarith) hk)
  generalize X ^ k₁ = Z at he ⊢
  obtain ⟨v, v1, v2⟩ := hA V y B r o d
  obtain ⟨n, t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := eventually_one_le_weighted_norm_sq V y (K * B ^ 2) o (mem_span_of_bounded_multiple o d.1 (fun i j => by
    exact_mod_cast (v1 i j).trans (mul_le_mul_of_nonneg_right hK (by positivity))) v2)
  have s1 : (((K * B ^ 2 + 3) ^ c₁ : ℕ) : ℝ) ≤ (K * X ^ 2 + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K * B ^ 2 + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((K * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K * B ^ 2 + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have mul_vec_eq_zero_of_det_ne_zero : ‖y‖ ≤ (X + C₂) * C₂ := by
    have a1 := (dp.trans (exists_square_decomposition_of_quartic y m).2).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C₂] : C₂ ≤ Real.exp C₂)
      (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp] at a1
    rw [← div_le_iff₀ C0]
    linarith
  have determinant_product_equations_of_pos := mul_le_mul (le_abs_self E₀) (add_le_add le_rfl mul_vec_eq_zero_of_det_ne_zero : 1 + ‖y‖ ≤ _) (by positivity) (abs_nonneg E₀)
  have det_102 : 0 ≤ |E₀| * (1 + (X + C₂) * C₂) := by positivity
  have dominates_ackermann_of_graded_generators := norm_nonneg y
  have inv_seven_mem_valuation_subring : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have h_loc_5823 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have h_loc_2295 := Real.add_one_le_exp Z
  rw [add_mul 1, one_mul] at he
  refine ⟨Y, by linarith, st κ θ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) matrix_submodule_bound_combined integral_base_of_positive_level fun g bounded_relation_complexity_of_section_coordinate hg => ?_⟩
  rw [← dot_product_singleton_words] at hg
  obtain ⟨i₀, I, -, q⟩ := co g (Real.exp Z)⁻¹ (fun i v => SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i (g *ᵥ c.pt v)) bounded_relation_complexity_of_section_coordinate (by rwa [hg]) (by
    rw [hg, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)) fun _ _ _ => rfl
  exact ⟨i₀, I, q⟩

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
