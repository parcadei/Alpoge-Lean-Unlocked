import P.GradedOperatorExpansion_M88889
import P.BlockMatrixNormEstimate_M54093

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem fermionic_vacuum_relations_hold : intermediate_valuation_hypothesis_3 := by
  intro K F _ _ _ _ _ _ D a la h2 hR v j k k' m hm wed_100 hj hA hB h12 neg_three_quarters_lt_im v0
  haveI := hR.etale_solution_iff
  obtain ⟨C, hx, hz, hp, hz', h_loc_17291⟩ := hR.exists_block_matrix_of_scale_conditions h2
  rcases le_or_gt ‖v‖ m with hvm | hvm
  · refine ⟨0, le_of_value_le ?_⟩
    rw [map_zero, zero_mul, zero_mul, sub_zero]
    exact ((hR.1.le 0 2).2.val_173).trans ((one_le_div (norm_pos_iff.2 v0)).2 hvm)
  have hv1 := wed_100.le
  have hj1 : ‖j‖ ≤ 1 := hj.trans hv1
  have hT : ∀ (R : CompatibleValuationFamily K (a 1)) x, R.ρ x (hom_200 K (a 1)) ≠ 0 := fun R x e =>
    R.residue_difference_mem x (by rw [e]; exact (R.G x).C.zero_mem)
  have hA' : o153732 ((C.z - 1) ^ 2 + dot_product_ad_eq j hj1 * (C.z - 1) - (dot_product_ad_eq v hv1 * (1 + hom_200 K (a 1))) ^ 2) <
      o153732 (dot_product_ad_eq v hv1 : complex_function_subalgebra K (a 1)) ^ 2 := by
    rw [norm_lift_eq]
    have e : (((C.z - 1) ^ 2 + dot_product_ad_eq j hj1 * (C.z - 1) - (dot_product_ad_eq v hv1 * (1 + hom_200 K (a 1))) ^ 2 : complex_function_subalgebra K (a 1)) : F) =
        is_term_sum a ^ 2 + algebraMap K F j * is_term_sum a - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [is_term_sum, ← hz]; push_cast [coe_integral_scalar, coe_parameter_eq]; all_goals ring
    exact (congrArg (exists_fixed_tripotent_of_idempotent K (a 1)) e).trans_lt (IntegralLieBracketBasis.exists_fixed_tripotent_of_idempotent h2 (pow_pos (norm_pos_iff.2 v0) 2) hA)
  have hB' : o153732 ((C.x - hom_200 K (a 1)) ^ 2 + dot_product_ad_eq j hj1 * (C.x - hom_200 K (a 1)) * hom_200 K (a 1) -
      (dot_product_ad_eq v hv1 * (1 + hom_200 K (a 1))) ^ 2) < o153732 (dot_product_ad_eq v hv1 : complex_function_subalgebra K (a 1)) ^ 2 := by
    rw [norm_lift_eq]
    have e : (((C.x - hom_200 K (a 1)) ^ 2 + dot_product_ad_eq j hj1 * (C.x - hom_200 K (a 1)) * hom_200 K (a 1) -
        (dot_product_ad_eq v hv1 * (1 + hom_200 K (a 1))) ^ 2 : complex_function_subalgebra K (a 1)) : F) =
        valuation_parameter_2 a ^ 2 + algebraMap K F j * valuation_parameter_2 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [valuation_parameter_2, ← hx]; push_cast [coe_integral_scalar, coe_parameter_eq]; all_goals ring
    exact (congrArg (exists_fixed_tripotent_of_idempotent K (a 1)) e).trans_lt (IntegralLieBracketBasis.exists_fixed_tripotent_of_idempotent h2 (pow_pos (norm_pos_iff.2 v0) 2) hB)
  have exists_norm_reduction : o153732 ((dot_product_ad_eq v hv1 * (1 + hom_200 K (a 1))) ^ 2 : complex_function_subalgebra K (a 1)) ≤ o153732 (dot_product_ad_eq v hv1 : complex_function_subalgebra K (a 1)) ^ 2 := by
    rw [sum_compl_coordinates_pow_nonneg_1]; exact pow_le_pow_left₀ (exists_finite_order_perturbation _) (mul_le_left_1 _ _) 2
  have h_ne_41 : o153732 (dot_product_ad_eq j hj1 : complex_function_subalgebra K (a 1)) ≤ o153732 (dot_product_ad_eq v hv1 : complex_function_subalgebra K (a 1)) := by rw [norm_lift_eq, norm_lift_eq]; exact hj
  have complex_transform : o153732 (C.z - 1) ≤ o153732 (dot_product_ad_eq v hv1 : complex_function_subalgebra K (a 1)) := norm_le_of_quadratic_error h_ne_41 exists_norm_reduction hA' (exists_finite_order_perturbation _)
  have h_le_5577 : o153732 (C.x - hom_200 K (a 1)) ≤ o153732 (dot_product_ad_eq v hv1 : complex_function_subalgebra K (a 1)) :=
    norm_le_of_quadratic_error (f := C.x - hom_200 K (a 1)) (c := dot_product_ad_eq j hj1 * hom_200 K (a 1)) (w := (dot_product_ad_eq v hv1 * (1 + hom_200 K (a 1))) ^ 2)
      ((mul_le_left_1 _ _).trans h_ne_41) exists_norm_reduction ((congrArg o153732 (by ring)).trans_lt hB') (exists_finite_order_perturbation _)
  have h_loc_13742 : o153732 (dot_product_ad_eq v hv1 : complex_function_subalgebra K (a 1)) < 1 := by rw [norm_lift_eq]; exact wed_100
  have eval_smul_transform : ∀ (R : CompatibleValuationFamily K (a 1)) x, R.ρ x C.x = R.ρ x (hom_200 K (a 1)) := fun R x =>
    sub_eq_zero.1 (by rw [← map_sub]; exact R.z (h_le_5577.trans_lt h_loc_13742) x)
  have h_loc_13099 : ∀ (R : CompatibleValuationFamily K (a 1)) x, R.ρ x C.z = 1 := fun R x => by
    have := R.z (complex_transform.trans_lt h_loc_13742) x
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have h_loc_19292 : o153732 (C.x * hom_200 K (a 1)) = 1 := by
    have := C.completion_limit_of_lie_relations (u := C.x * hom_200 K (a 1)) (g := 1) (fun R x => by
      rw [map_mul, eval_smul_transform]; exact mul_ne_zero (hT R x) (hT R x))
    rwa [mul_one, operator_one] at this
  have nz : o153732 C.z = 1 := by
    have := C.completion_limit_of_lie_relations (u := C.z) (g := 1) (fun R x => by rw [h_loc_13099]; exact one_ne_zero)
    rwa [mul_one, operator_one] at this
  have shifted_commutator_sandwich_eq_zero : ‖k‖ ≤ 1 := by
    have b : exists_fixed_tripotent_of_idempotent K (a 1) (algebraMap K F k * (a 0 * a 1)) ≤ 1 := by
      have e : algebraMap K F k * (a 0 * a 1) =
          exists_coordinate_slice_degree_lt_three D a la 0 1 - (exists_coordinate_slice_degree_lt_three D a la 0 1 - algebraMap K F k * a 0 * a 1) := by ring
      rw [e]
      exact exists_subst_hom_preserving_constant (hR.1.le 0 1).2.val_173 ((h12.value_group_bound_le h2).trans (max_le (hvm.trans wed_100).le zero_le_one))
    rw [action_equivariant_and_weight_invariant] at b
    have e2 : exists_fixed_tripotent_of_idempotent K (a 1) (a 0 * a 1) = 1 := by rw [← hx]; exact h_loc_19292
    rw [e2, mul_one] at b
    exact b
  have h_le_1861 : ‖k'‖ ≤ 1 := by
    have b : exists_fixed_tripotent_of_idempotent K (a 1) (algebraMap K F k' * a 2) ≤ 1 := by
      have e : algebraMap K F k' * a 2 = exists_coordinate_slice_degree_lt_three D a la 2 3 - (exists_coordinate_slice_degree_lt_three D a la 2 3 - algebraMap K F k' * a 2) := by ring
      rw [e]
      exact exists_subst_hom_preserving_constant (hR.1.le 2 3).2.val_173 ((neg_three_quarters_lt_im.value_group_bound_le h2).trans (max_le (hvm.trans wed_100).le zero_le_one))
    rw [action_equivariant_and_weight_invariant] at b
    have e2 : exists_fixed_tripotent_of_idempotent K (a 1) (a 2) = 1 := by rw [← hz]; exact nz
    rw [e2, mul_one] at b
    exact b
  have h_le_2498 : o153732 (hom_200 K (a 1) * C.x' - C.x * C.t' - dot_product_ad_eq k shifted_commutator_sandwich_eq_zero * C.x * hom_200 K (a 1)) ≤ m := by
    have e : ((hom_200 K (a 1) * C.x' - C.x * C.t' - dot_product_ad_eq k shifted_commutator_sandwich_eq_zero * C.x * hom_200 K (a 1) : complex_function_subalgebra K (a 1)) : F) =
        exists_coordinate_slice_degree_lt_three D a la 0 1 - algebraMap K F k * a 0 * a 1 := by
      rw [← h_loc_17291, ← hx]; push_cast [coe_integral_scalar, coe_parameter_eq]; all_goals ring
    exact (congrArg (exists_fixed_tripotent_of_idempotent K (a 1)) e).trans_le ((h12.value_group_bound_le h2).trans (max_le le_rfl hm.le))
  have h_le_7610 : o153732 (C.z' - dot_product_ad_eq k' h_le_1861 * C.z) ≤ m := by
    have e : ((C.z' - dot_product_ad_eq k' h_le_1861 * C.z : complex_function_subalgebra K (a 1)) : F) = exists_coordinate_slice_degree_lt_three D a la 2 3 - algebraMap K F k' * a 2 := by
      rw [← hz', ← hz]; push_cast [coe_integral_scalar]; all_goals ring
    exact (congrArg (exists_fixed_tripotent_of_idempotent K (a 1)) e).trans_le ((neg_three_quarters_lt_im.value_group_bound_le h2).trans (max_le le_rfl hm.le))
  obtain ⟨γ, h_loc_7326, hγ⟩ := C.block_matrix_norm_estimate (period_growth_of_norm_le_one v hv1) (period_growth_of_norm_le_one j hj1) (period_growth_of_norm_le_one k shifted_commutator_sandwich_eq_zero) (period_growth_of_norm_le_one k' h_le_1861)
    (fiber_operator_ne_zero (by rw [norm_lift_eq]; exact norm_pos_iff.2 v0)) h_ne_41 hm.le hA' hB' h_le_2498 h_le_7610
  obtain ⟨h_ne_zero_397, h_ne_zero_669⟩ := h_loc_7326
  refine ⟨h_ne_zero_397 + k - k', le_of_value_le ?_⟩
  rw [norm_lift_eq] at hγ
  have e : ((C.p - (γ + dot_product_ad_eq k shifted_commutator_sandwich_eq_zero - dot_product_ad_eq k' h_le_1861) * C.x * C.z : complex_function_subalgebra K (a 1)) : F) =
      exists_coordinate_slice_degree_lt_three D a la 0 2 - algebraMap K F (h_ne_zero_397 + k - k') * a 0 * a 2 := by
    rw [← hp, ← hx, ← hz]; push_cast [coe_integral_scalar, h_ne_zero_669, map_add, map_sub]; all_goals ring
  rw [← e]
  exact hγ

end w_arith.ValueGroupArithmetic
