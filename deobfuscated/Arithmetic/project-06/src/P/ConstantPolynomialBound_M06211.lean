import P.ExistsNonzeroIntegerSpecialization_M38878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial

theorem constant_polynomial_bound (hS : polynomial_support_condition_34) (hP : polynomial_product_bound) (polynomial_degree_condition_holds_11 : polynomial_degree_condition_58) (h_le_2148 : polynomial_support_condition_4) (hK : polynomial_witness_condition) (GroupActions : ℕ → ℕ)
    (hQ : packing_function_condition GroupActions) : polynomial_bound_condition (constantH_1 GroupActions) := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J z ρ u g τ γ M blo_104 hz hρ hu hM h_loc_9014
  obtain ⟨hι', hκ', hφ', hn', hs', h_le_515, val_151⟩ := hS ι κ φ n s k hι hκ hφ hn hnk hs
  have hH : ConstantTuple_1.packing_polynomial_bounds s k (constantH_1 GroupActions k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have one_sub_commutes_ad : GroupActions (trace_projected_ad_mul_ad k) + 1 ≤ constantH_1 GroupActions k := by
    unfold constantH_1 trace_projected_ad_mul_ad
    calc GroupActions (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (GroupActions (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (GroupActions (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (GroupActions (trace_projected_ad_mul_ad k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := blo_104
  have h_loc_7132 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le one_sub_commutes_ad) blo_104
  have h_loc_16021 : ((GroupActions (trace_projected_ad_mul_ad k) : ℕ) : ℝ) ≤ diagonal_homeomorph k * J := by
    have h1 : ((GroupActions (trace_projected_ad_mul_ad k) : ℕ) : ℝ) ≤ (constantH_1 GroupActions k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans one_sub_commutes_ad
    have h2 : (1 : ℝ) ≤ diagonal_homeomorph k := by exact_mod_cast (show 1 ≤ diagonal_homeomorph k by unfold diagonal_homeomorph; omega)
    exact h1.trans (blo_104.trans (le_mul_of_one_le_left h_loc_7132.le h2))
  obtain ⟨hτ', mat_106, first_period_eq, h_loc_3483⟩ := hP ι κ φ n s k hι hκ hφ hn hnk hs (constantH_1 GroupActions k) J z ρ u g τ γ M h_loc_7132 hH hM h_loc_9014
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, szp_100⟩ := hQ (augmented_variable_index ι φ s) (base_or_paired_fiber_index κ φ s) φ n s (trace_projected_ad_mul_ad k) hι' hκ' hφ' hn hn' hs'
    (diagonal_homeomorph k * J) (determinant_equations_of_special_linear s) (fun j f => eval z (u j f)) g (augmented_variable_weight n k τ u) (transform_filtered_polynomial k γ) (M' s z u M) h_loc_16021 hτ' mat_106 first_period_eq h_loc_3483
  obtain ⟨hrel, h_arg_2752⟩ := h_le_2148 ι κ φ n s k hι hκ hφ hn hnk hs (constantH_1 GroupActions k) (GroupActions (trace_projected_ad_mul_ad k)) J z ρ u g τ γ q hJ' one_sub_commutes_ad hH hq rat_norm_inv_two_le_one
  obtain ⟨p, hp, h_arg_894, hkp, h_loc_5765⟩ := szp_100 (y' n k q J z u) (e' n k q J τ z u) (augmented_polynomial_family n k τ ρ u)
    (polynomial_degree_condition_holds_11 ι κ φ n s k hι hκ hφ hn hnk hs (constantH_1 GroupActions k) (GroupActions (trace_projected_ad_mul_ad k)) J z ρ u g τ γ q hJ' one_sub_commutes_ad hH hq rat_norm_inv_two_le_one) hrel h_arg_2752
  refine ⟨p, hp, fun hd => h_arg_894 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _), lt_trans h_le_515 hkp, ?_⟩
  exact hK ι κ φ n s k hι hκ hφ hn hnk hs (constantH_1 GroupActions k) J z ρ u g τ γ q h_loc_7132 hH p
    (fun h => h_arg_894 (Dvd.dvd.mul_right h _)) h_loc_5765

theorem integer_weight_of_polynomial_conditions (hS : polynomial_support_condition_34) (hP : polynomial_product_bound) (polynomial_degree_condition_holds_11 : polynomial_degree_condition_58) (h_le_2148 : polynomial_support_condition_4) (hK : polynomial_witness_condition) : w_arith.E.finsupp_integer_weight_compatibility :=
  fun GroupActions hQ => constant_polynomial_bound hS hP polynomial_degree_condition_holds_11 h_le_2148 hK GroupActions hQ

theorem integer_weight_of_polynomial_bounds (hS : polynomial_support_condition_34) (hP : polynomial_product_bound) (polynomial_degree_condition_holds_11 : polynomial_degree_condition_58) (h_le_2148 : polynomial_support_condition_4) (hKc : augmented_witt_lift_evaluation_condition) (polynomial_height_condition_holds_8 : integer_witt_lift_eval_eq_zero) (hKs : polynomial_witness_of_evaluation_and_height_1) :
    w_arith.E.finsupp_integer_weight_compatibility :=
  integer_weight_of_polynomial_conditions hS hP polynomial_degree_condition_holds_11 h_le_2148 (hKs hKc polynomial_height_condition_holds_8)

theorem polynomial_estimate_of_product_bound (hS : polynomial_support_condition_34) (hP : polynomial_product_bound) (polynomial_degree_condition_holds_11 : polynomial_degree_condition_58) (h_le_2148 : polynomial_support_condition_4) (h1 : polynomial_relation_existence_condition) (h2 : mv_polynomial_presentation_condition)
    (h3 : augmented_witt_filtered_product_membership) (h4 : number_field_valuation_condition_174) (h5 : augmented_witt_coefficient_decomposition) (hBC : augmented_witt_lift_coeff_membership) (h_le_1955 : filtered_transform_degree_constraints) (hC : specialization_polynomial_degree_condition)
    (polynomial_height_condition_holds_8 : integer_witt_lift_eval_eq_zero) (hKs : polynomial_witness_of_evaluation_and_height_1) : w_arith.E.finsupp_integer_weight_compatibility :=
  integer_weight_of_polynomial_bounds hS hP polynomial_degree_condition_holds_11 h_le_2148 (hC h1 h2 h3 h4 h5 hBC h_le_1955) polynomial_height_condition_holds_8 hKs

theorem polynomial_estimate_of_extension_height_bound (hS : polynomial_support_condition_34) (hP : polynomial_product_bound) (polynomial_degree_condition_holds_11 : polynomial_degree_condition_58) (h_le_2148 : polynomial_support_condition_4) (h1 : polynomial_relation_existence_condition) (h2 : mv_polynomial_presentation_condition) (hB : integer_specialization_conversion_condition)
    (hW : matrix_transform_condition_1) (h_inj_100 : augmented_witt_lift_coeff_eval) (h_loc_1282 : augmented_witt_lift_coeff_mem_weighted_submodule) (hRT : algebraic_dependence_condition_1) (hBC : augmented_witt_lift_coeff_membership) (h_le_7061 : height_bound_of_extension)
    (h5 : augmented_witt_coefficient_decomposition) (h_le_1955 : filtered_transform_degree_constraints) (hC : specialization_polynomial_degree_condition) (polynomial_height_condition_holds_8 : integer_witt_lift_eval_eq_zero) (hKs : polynomial_witness_of_evaluation_and_height_1) : w_arith.E.finsupp_integer_weight_compatibility :=
  integer_weight_of_polynomial_bounds hS hP polynomial_degree_condition_holds_11 h_le_2148
    (hC h1 h2 (hRT h1 h2 hB hW h_inj_100 h_loc_1282) (h_le_7061 h1 h2 hBC) h5 hBC h_le_1955) polynomial_height_condition_holds_8 hKs

end w_arith.E.finsupp_integer_weight_compatibility
