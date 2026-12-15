module
public import P.ExistsLipschitzRemainder_M97119

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

theorem vojta_bound_transfer (hL : AbsoluteValueExtensionLaws) (h_loc_14065 : number_field_valuation_hypothesis_5) (contains_special_linear_2 : valuation_comparison_condition_6) (h_loc_6143 : adapted_derivation_basis)
    (h_arg_14714 : number_field_valuation_approximation) (formHeight_1 : number_field_extension_condition_11) (h_arg_1949 : number_field_valuation_condition_115) (h_arg_8610 : local_valuation_condition_1)
    (h_arg_7048 : local_number_field_condition) {G₀ : ℕ → ℕ} (h_loc_9701 : vojta_conjecture G₀) {G : ℕ → ℕ} (h : vojta_bound_condition_2 G) : finite_arithmetic_condition_2 := by
  intro k _ _ V K A p D hK hA hD r ε hε
  obtain ⟨g, hg⟩ := exists_lipschitz_remainder (e := faltings_coset_bound G) (err := fun g d L ↦ L + G (g + d)) hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1
    h_arg_1949 h_arg_8610 h_arg_7048 h_loc_9701 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, int_109, h_le_452⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (faltings_coset_bound G g))
  refine ⟨Z, int_109, fun h_loc_24946 legendre_parameter number_field_log_bound h_loc_4966 h_loc_10252 h_le_8600 ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_le_452 h_loc_24946 legendre_parameter number_field_log_bound h_loc_4966 h_loc_10252 h_le_8600
  set M : ℕ := (Finset.range (r * finrank ℚ k + 1)).sup fun d ↦ G (g + d) with hM
  refine ⟨C + Real.log |(discr k : ℝ)| + M, fun F _ _ _ hF P hP T j ↦ ?_⟩
  have exists_weighted_homogeneous_monic_relation : finrank ℚ F ≤ r * finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k F, mul_comm]
    exact Nat.mul_le_mul_right _ hF
  have h_loc_3608 : finrank ℚ F ∈ Finset.range (r * finrank ℚ k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation)
  have h_loc_3028 : G (g + finrank ℚ F) ≤ M := Finset.le_sup (f := fun d ↦ G (g + d)) h_loc_3608
  have hbound := hC F P hP (Finset.mem_image_of_mem _ h_loc_3608) T j
  have height_ratio_le : (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ M := by
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; positivity
    · calc (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ G (g + finrank ℚ F) :=
            div_le_self (by positivity) (by exact_mod_cast hpos)
        _ ≤ M := by exact_mod_cast h_loc_3028
  simp only [add_div] at hbound
  unfold relative_discriminant_height
  linarith

end w_arith.MonotoneChainCompleteness.number_field_valuation_product_condition
