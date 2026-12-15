import P.ShiftedPolynomialRelations_M83255

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm

theorem integral_polynomial_condition_22 : arithmetic_coefficient_condition_2 := by
  intro h_loc_4793 h_loc_12389 h_loc_667 h_loc_25078 h_loc_12193 F _ _ r hr X h_loc_24386 hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, eval_eq_zero_of_aeval_eq_zero_of_indep, bounded_aeval_int, map_polynomial_family_comp, hnc, hgcd⟩ := h_loc_4793 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero h_loc_24386 hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have h_loc_5544 : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have h_loc_1568 := h_loc_12389 F a c ha hc hb
  rw [h_loc_5544] at h_loc_1568
  obtain ⟨transform_germ_index, nonarchimedean_sum_le_one_mul, a₂, hna, h_arg_1378, complex_linear_part_basis, h_arg_9234, h_arg_2731⟩ := h_loc_667 F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, exists_uniform_quadratic_action_bound, antilinear_part_eq, h_loc_10522, h_arg_11585⟩ := h_loc_667 F r hr (c - a) hb
  obtain ⟨unit_of_sub_mem_nonunits, h_arg_11346, c₂, h_loc_5992, semiconj_complexify_pow, aeval_tower_eq_eval_map, polynomial_bound_property, h_arg_5598⟩ := h_loc_667 F r hr c hc
  obtain ⟨ζ, α, uniform_bound_self_adjoint_integral_matrix, hsa, eα, na1, na2, h_arg_4448⟩ := h_loc_25078 F r (by omega) a ha
  obtain ⟨ξ, β, exists_subst_hom_preserving_constant, qua_113, eβ, h_loc_15512, h_arg_5354, h_loc_4287⟩ := h_loc_25078 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, leibniz_defect_le_1, integer_ring_eq, field_equality⟩ := h_loc_12193 F a c hc
  refine ⟨⟨a, c, transform_germ_index, ub, unit_of_sub_mem_nonunits, nonarchimedean_sum_le_one_mul, nb, h_arg_11346, a₂, b₂, c₂, ζ, α, ξ, β, uniform_bound_self_adjoint_integral_matrix, exists_subst_hom_preserving_constant, s₀, t₀, M₀,
    complex_linear_part_basis, antilinear_part_eq, aeval_tower_eq_eval_map, eα, eβ, leibniz_defect_le_1, hc, ⟨hna, hnb, h_loc_5992, hsa, qua_113, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      eval_eq_zero_of_aeval_eq_zero_of_indep := eval_eq_zero_of_aeval_eq_zero_of_indep
      bounded_aeval_int := bounded_aeval_int
      map_polynomial_family_comp := map_polynomial_family_comp
      not_countable_image_ball := hnc
      gcd := hgcd
      inv_product_pos_and_le_inv_mul_pow := by linarith
      uniform_bound_self_adjoint_integral_matrix := ⟨h_arg_1378, h_arg_9234, h_arg_2731⟩
      exists_subst_hom_preserving_constant := ⟨exists_uniform_quadratic_action_bound, h_loc_10522, h_arg_11585⟩
      sc := ⟨semiconj_complexify_pow, polynomial_bound_property, h_arg_5598⟩
      integer_data_eq := ⟨na1, na2, h_arg_4448⟩
      integer_ring_data_1 := ⟨h_loc_15512, h_arg_5354, h_loc_4287⟩
      integer_ring_eq := integer_ring_eq
      field_equality := field_equality }

end w_arith.F
