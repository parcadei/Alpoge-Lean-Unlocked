module
public import P.ExistsLipschitzRemainder_M16272

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.weighted_ideal_sheaf_reduction
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness ProperIntegralVariety

theorem local_product_formula_bound (hL : AbsoluteValueExtensionLaws) (h_loc_14065 : number_field_valuation_hypothesis_5) (contains_special_linear_2 : valuation_comparison_condition_6) (h_loc_6143 : adapted_derivation_basis)
    (h_arg_14714 : number_field_valuation_approximation) (formHeight_1 : number_field_extension_condition_11) (h_arg_1949 : number_field_valuation_condition_115) (h_arg_8610 : MonotoneChainCompleteness.local_valuation_condition_1)
    (h_arg_7048 : local_number_field_condition) (h_loc_8050 : satisfies_product_formula) (h_arg_195 : ArithmeticValuations.local_valuation_condition_1) {G₀ : ℕ → ℕ}
    (h_loc_9701 : vojta_conjecture G₀) {G : ℕ → ℕ} (h : algebraic_place_condition G) : height_place_sum_discriminant_inequality := by
  intro k _ _ V K A p Y W c hK hA hYW r ε hε
  obtain ⟨g, hg⟩ := exists_lipschitz_remainder (e := faltings_coset_bound G) (err := fun g d L ↦ L + G (g + d)) hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1
    h_arg_1949 h_arg_8610 h_arg_7048 h_loc_8050 h_arg_195 h_loc_9701 h k V K A p Y W c hK hA hYW ε hε
  obtain ⟨Z, int_109, h_le_452⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (faltings_coset_bound G g))
  refine ⟨Z, int_109, fun h_loc_24946 legendre_parameter prime_exponent has_lift h_loc_4966 h_loc_10252 h_loc_2689 h_le_8808 ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_le_452 h_loc_24946 legendre_parameter prime_exponent has_lift h_loc_4966 h_loc_10252 h_loc_2689 h_le_8808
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

theorem global_product_formula_bound (hL : AbsoluteValueExtensionLaws) (h_loc_14065 : number_field_valuation_hypothesis_5) (contains_special_linear_2 : valuation_comparison_condition_6)
    (h_loc_6143 : adapted_derivation_basis) (h_arg_14714 : number_field_valuation_approximation) (formHeight_1 : number_field_extension_condition_11) (h_arg_1949 : number_field_valuation_condition_115)
    (h_arg_8610 : MonotoneChainCompleteness.local_valuation_condition_1) (h_arg_7048 : local_number_field_condition) (h_loc_8050 : satisfies_product_formula)
    (h_arg_195 : ArithmeticValuations.local_valuation_condition_1) {G₀ : ℕ → ℕ} (h_loc_9701 : vojta_conjecture G₀) {G : ℕ → ℕ}
    (h : number_field_place_criterion G) : arithmetic_valuation_condition_31 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := exists_lipschitz_remainder hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_8050 h_arg_195 h_loc_9701 h k V K A p
    Y W c hK hA hYW ε hε
  obtain ⟨Z, int_109, h_le_452⟩ := hg {G g}
  refine ⟨Z, int_109, fun h_loc_24946 legendre_parameter prime_exponent has_lift h_loc_4966 h_loc_10252 h_loc_2689 h_le_8808 r ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_le_452 h_loc_24946 legendre_parameter prime_exponent has_lift h_loc_4966 h_loc_10252 h_loc_2689 h_le_8808
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j ↦ ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have h_loc_10630 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have h_loc_3028 : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d ↦ G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le h_loc_10630))
  have h_lt_325 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have key := hC F P hP (Finset.mem_singleton_self _) T j
  have hX : 0 ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) := by positivity
  have hlo_101 : (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F ≤ M * (1 + L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h_loc_3028 (by linarith))
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hX
    · exact div_le_self hX (by exact_mod_cast h0)
  have mem_of_coeff_mem : C ≤ max C 0 * (1 + L) :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * legendre_parameter.height_1 P + C := key
    _ ≤ ε * legendre_parameter.height_1 P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.weighted_ideal_sheaf_reduction

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations

theorem weighted_ideal_sheaf_reduction_holds : weighted_ideal_sheaf_reduction :=
  fun hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_8050 h_arg_195 _ h_loc_9701 _ ↦
    ⟨weighted_ideal_sheaf_reduction.local_product_formula_bound hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_8050 h_arg_195 h_loc_9701,
      weighted_ideal_sheaf_reduction.global_product_formula_bound hL h_loc_14065 contains_special_linear_2 h_loc_6143 h_arg_14714 formHeight_1 h_arg_1949 h_arg_8610 h_arg_7048 h_loc_8050 h_arg_195
        h_loc_9701⟩

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
