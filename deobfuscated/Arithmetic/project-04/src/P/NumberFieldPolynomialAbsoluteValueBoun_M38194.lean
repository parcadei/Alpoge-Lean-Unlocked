import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open NumberField Height Module Polynomial

theorem number_field_polynomial_absolute_value_bound : integral_extension_abs_value_extension_condition := by
  intro hS hD d ε hε
  obtain ⟨B, hB⟩ := hD d ε hε
  refine ⟨max B 0, fun f hm exists_weighted_homogeneous_monic_relation hdisc α hα β hβ => ?_⟩
  have h1 := (hB f exists_weighted_homogeneous_monic_relation hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  have h_le_8055 : 1 ≤ inv_product_pos_and_le_inv_mul_pow f.discr := (hS.1 f.discr).1
  have h_le_1297 : inv_product_pos_and_le_inv_mul_pow f.discr ≤ |(f.discr : ℝ)| := (hS.1 f.discr).2.1 hdisc
  have h_loc_7229 : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  have computability_principle_3 : inv_product_pos_and_le_inv_mul_pow f.discr ≤ integer_polynomial_height_1 f := by
    unfold integer_polynomial_height_1
    apply le_min h_le_1297
    have := Real.one_le_rpow h_loc_7229 parabolic_lie_automorphism_exp_of_nilpotent_ad
    nlinarith
  have hdb : 0 < integer_polynomial_height_1 f := lt_of_lt_of_le (by linarith) computability_principle_3
  calc ‖α - β‖ ≤ B * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow f.discr ^ ε := h1
    _ ≤ max B 0 * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ max B 0 * integer_polynomial_height_1 f * integer_polynomial_height_1 f ^ ε := by
        gcongr
    _ = max B 0 * integer_polynomial_height_1 f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
