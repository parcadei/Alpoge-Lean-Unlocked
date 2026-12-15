import P.EvalWeightedHomogeneousScale_M22802
import P.ExistsResultantBezoutCoeffs_M90109
import P.IntegerHeightLeOfLogLe_M86113
import P.OneLeExponent_M73086
import P.NumberFieldLogBoundNonneg_M28260
import P.NormFieldTransform_M05553
import P.ReducedEvaluationEqOneIff_M85618
import P.LogAbsNormNonneg_M41860
import P.ExistsUniformIndepResiduePair_M36048
import P.IntegerWeightMulLe_M93981

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open NumberField Module

private theorem exists_integral_majorant_family {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    {X : F} (h_loc_24386 : X ≠ 0) (hX1 : X ≠ 1)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) :
    ∃ R : IntegralCoefficientData F r, R.MultiplicativeMajorantFamily X := by
  obtain ⟨a, c, hc, hac, eval_eq_zero_of_aeval_eq_zero_of_indep, bounded_aeval_int, map_polynomial_family_comp, hnc, hgcd⟩ :=
    translated_height_bound X (3 * finrank ℚ F + 1) (by positivity) hX
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h_loc_24386 hcF (by simpa using hac.symm)
  have hb : c - a ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hX1 (mul_right_cancel₀ hcF (by rw [← hac, one_mul]))
  have h_loc_1568 := principal_radical_le_degree_mul_radical a c ha hc hb
  rw [hac, mul_div_cancel_right₀ _ hcF] at h_loc_1568
  obtain ⟨transform_germ_index, nonarchimedean_sum_le_one_mul, a₂, hna, h_arg_10910, complex_linear_part_basis, h_arg_636, h_arg_6638⟩ := exists_uniform_indep_residue_pair r hr a ha
  obtain ⟨ub, nb, b₂, hnb, h_arg_3245, antilinear_part_eq, h_arg_10368, h_arg_8135⟩ := exists_uniform_indep_residue_pair r hr (c - a) hb
  obtain ⟨unit_of_sub_mem_nonunits, not_countable_image_ball, c₂, h_loc_5992, sc₁, aeval_tower_eq_eval_map, sc₂, sc₃⟩ := exists_uniform_indep_residue_pair r hr c hc
  obtain ⟨ζ, α, uniform_bound_self_adjoint_integral_matrix, hsa, eα, integer_data_eq⟩ := exists_bounded_root_of_unity_twist r (by omega) a ha
  obtain ⟨ξ, β, exists_subst_hom_preserving_constant, qua_113, eβ, integer_ring_data_1⟩ := exists_bounded_root_of_unity_twist r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, leibniz_defect_le_1, integer_ring_eq, field_equality⟩ := exists_resultant_bezout_coeffs a c hc
  exact ⟨⟨a, c, transform_germ_index, ub, unit_of_sub_mem_nonunits, nonarchimedean_sum_le_one_mul, nb, not_countable_image_ball, a₂, b₂, c₂, ζ, α, ξ, β, uniform_bound_self_adjoint_integral_matrix, exists_subst_hom_preserving_constant, s₀, t₀, M₀, complex_linear_part_basis, antilinear_part_eq, aeval_tower_eq_eval_map, eα,
      eβ, leibniz_defect_le_1, hc, hna, hnb, h_loc_5992, hsa, qua_113, hM⟩,
    { hX := hac, ha, hb, eval_eq_zero_of_aeval_eq_zero_of_indep, bounded_aeval_int, map_polynomial_family_comp, not_countable_image_ball := hnc, gcd := hgcd, inv_product_pos_and_le_inv_mul_pow := h_loc_1568.trans (by gcongr)
      uniform_bound_self_adjoint_integral_matrix := ⟨h_arg_10910, h_arg_636, h_arg_6638⟩, exists_subst_hom_preserving_constant := ⟨h_arg_3245, h_arg_10368, h_arg_8135⟩, sc := ⟨sc₁, sc₂, sc₃⟩, integer_data_eq, integer_ring_data_1, integer_ring_eq, field_equality }⟩

private theorem height_radical_exp_bound {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (X : F) (R : IntegralCoefficientData F r) (hR : R.MultiplicativeMajorantFamily X)
    (weight_difference_bound : δ * AbcStatement_1.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement_1.ht X - AbcStatement_1.logarithmicRadical_1 X)
    (h_loc_15676 : (combined_polynomial_bound_1 (finrank ℚ F) r : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F ≤ AbcStatement_1.ht X) :
    w_arith.translated_modular_norm.BoundedIntegralSolution (finrank ℚ F) r δ (AbcStatement_1.ht X) (combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F)
        (integral_presentation_values R) := by
  obtain ⟨szp_100, h_loc_13464, hunit, h_loc_18716⟩ := majorant_log_height_bound r hr X R hR h_loc_15676
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := height_radical_finset_bound r hr δ X R hR weight_difference_bound h_loc_15676
  exact ⟨eval_presentation_relation R, ⟨hc, hm⟩, szp_100, h_loc_13464, hunit, h_loc_18716, hnc, hlo, hhi⟩

private theorem five_le_combined_polynomial_bound (d r : ℕ) : 5 ≤ combined_polynomial_bound_1 d r := by
  have := Nat.one_le_pow 3 (d + 1) d.succ_pos
  unfold combined_polynomial_bound_1 integral_degree_bound_5
  linarith [Nat.zero_le ((d + 1) * r ^ 4)]

theorem combined_polynomial_field_bound : w_arith.translated_modular_norm.is_field_bound combined_polynomial_bound_1 := by
  intro F _ _ d r hd hr δ x prime_bound_le hδ1 _ _ h_loc_1568 h_loc_15676
  subst hd
  have h5 : (5 : ℝ) ≤ combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F :=
    (Nat.cast_le.2 (five_le_combined_polynomial_bound _ r)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_field_log_bound F))
  obtain ⟨X, h_loc_24386, hX1, hX, h_loc_23044, weight_difference_bound⟩ :=
    exists_bounded_place_witness x δ prime_bound_le.le hδ1 h_loc_1568 (h5.trans h_loc_15676)
  obtain ⟨R, hR⟩ := exists_integral_majorant_family r hr h_loc_24386 hX1 hX
  exact ⟨AbcStatement_1.ht X, integral_presentation_values R, h_loc_23044, height_radical_exp_bound r hr _ X R hR weight_difference_bound (h_loc_15676.trans h_loc_23044)⟩

end ExplicitBounds_1.NumberFieldIdeals_2
