import P.PadicComplexValuation_M31693
import P.NormalizedWeightCoordinates_M82013
set_option autoImplicit false
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.ExponentialDerivative

theorem level_presentation_criterion : polynomial_coefficient_condition_5 := fun _ L f B hf hb => exists_polynomial_of_periodic L f B hf hb

theorem tendsto_of_flat_valuation_transfer : number_field_mv_polynomial_condition := fun n K => by
  obtain ⟨m0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := dyadic_degree_bounds n K
  obtain ⟨p, h1, h2, h3⟩ := exists_dense_bounded_degree_sequence n K (sum_sq_norm_inner_matrix_mul_vec_eq m0) m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2
  refine ⟨p, h1, h2, fun g B hd h0 hb z hz hr => ?_⟩
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0 (by simp) (by simp; positivity))
  have hq : ((((n + K + 9) ^ 2) ^ (n + K + 9) ^ 2 : ℕ) : ℝ) ^ 13 ≤ (exists_ring_maps_with_nilpotent_images 3 (n + K + 9) : ℕ) := by
    rw [← Nat.cast_pow, Nat.cast_le]; exact exists_exponential_counting_parameters (by omega)
  obtain ⟨h4, h5⟩ := h3 g B hd.differentiableOn h0 hb z hz hr
  exact ⟨h4.trans (mul_le_mul_of_nonneg_right hq hB),
    h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hB) (Real.exp_pos _).le)⟩

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.ExponentialDerivative
