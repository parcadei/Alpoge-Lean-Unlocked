import P.CoefficientBoundOfAlgebraicIndependenc_M87277

namespace w_arith.IntermediateFieldIndependence_2.Height

theorem h_arg_1992.lead {a c : ℝ} {n₀ : ℤ} (h : ∀ n ≥ n₀, n * a ≤ c) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨m, hm⟩ := exists_int_gt (c / a)
  have h1 := h (max m n₀) (le_max_right _ _)
  have h2 : (m : ℝ) ≤ (max m n₀ : ℤ) := by exact_mod_cast le_max_left _ _
  rw [div_lt_iff₀ ha] at hm
  nlinarith

theorem global_absolute_value_bound_holds : arithmetic_growth_of_local_bounds := by
  intro mu fl matrix_coordinate_polynomial_of_nondegenerate L Ω F _ _ _ _ _ _ t ht hg C η hη c hc s hs h0
  obtain ⟨E, hE, hd, hm⟩ := matrix_coordinate_polynomial_of_nondegenerate L Ω F t ht hg C c hc s hs h0
  obtain ⟨c', n₀, hf⟩ := fl L Ω F t ht hg C η hη E hE
  have hu := (mu L Ω F t ht hg C).2.2
  rw [← sub_nonpos]
  refine h_arg_1992.lead (n₀ := max n₀ 2) (c := c' + c * (c - 1) / 2 * C.mem_level_three_of_related + (prime_matrix_condition_of_siegel_geometry Ω F - 1) * bivariate_polynomial_size (C.ν c) s -
    c * (c * (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2)) * η) fun n hn => ?_
  have h1 := (hm n (by omega)).1
  have h2 := (hf (c + n) (by omega)).1
  simp only [coefficient_bound_of_algebraic_independence, neg_zero, hu n (by omega), hu (c + n) (by omega), hd] at h1 h2
  push_cast at h1 h2
  linarith

end w_arith.IntermediateFieldIndependence_2.Height
