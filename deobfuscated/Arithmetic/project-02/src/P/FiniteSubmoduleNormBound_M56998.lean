import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem finite_submodule_norm_bound : submodule_generation_bound := by
  intro G h_le_420 h_loc_21030 h_le_1259 hU L Ω F _ _ _ _ _ _ t hB X b S M hM β a ha
  have hC := G.has_100
  have hR := G.valuation_group_data.mean L Ω t hB
  have hV := hM.toCompatibleValuationReductions
  have g1 := fun i => ((h_le_420 L Ω F t hB X b).2 S M.toResidueValuationFamily hV i).2.1
  have h_loc_12340 := (h_loc_21030 L Ω F t hB X b S M hM β).2.2.1
  obtain ⟨exists_uniform_arithmetic_bound_1, exists_uniform_valuation_constant_1, h_arg_1513⟩ := h_le_1259 L Ω F t hB X b S M hM β
  obtain ⟨m, m1, dot_product_singleton_words⟩ := h_arg_1513 a ha
  have p0 : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ξ hξ => zpow_ne_zero _ fun h => by simpa [h] using (exists_uniform_arithmetic_bound_1 ξ (m1 ξ hξ)).1
  generalize hp : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at dot_product_singleton_words p0
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at h_loc_12340
  have pair_eq_code_of_equality := div_ne_zero ha p0
  have f1 : ∀ x, M.Over x β → x.valuation_pow_degree_le_of_total_degree_le (a / p) = 0 := fun x hx => by rw [x.ord_div hC.intermediate_field_polynomial_condition_holds_6 ha p0, (dot_product_singleton_words x hx).2, sub_self]
  obtain ⟨c, c0, hc⟩ := hV.exists_period_endomorphism (g1 β.1) pair_eq_code_of_equality
  have com_109 : β ∉ S.filtration_data_of_injective_cast → β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c • (a / p))) = 0 := fun hβ => by
    have := hM.embedding_weight_correction hC hR g1 β pair_eq_code_of_equality
    rw [if_neg hβ, add_zero, hV.order_eq_of_normalized hC hR _ hc] at this
    exact this.symm.trans (order_sum_eq_zero f1)
  generalize hk : β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c • (a / p))) = k at com_109
  have exp_ad_of_small_fixed_vector : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, h_loc_12340, one_zpow]
  have u1 : M.v β.1 (c • (a / p) / M.par β ^ k) = 1 := by rw [map_div₀, hc, exp_ad_of_small_fixed_vector, div_one]
  have triple_sub_one_mul_eq_zero : β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c • (a / p) / M.par β ^ k)) = 0 := by
    rw [hV.reduction_div_of_unit hc.le exp_ad_of_small_fixed_vector, β.2.ord_div hC.intermediate_field_polynomial_condition_holds_6 ((hV.valuation_eq_one_iff_red_ne_zero hc.le).mp hc) ((hV.valuation_eq_one_iff_red_ne_zero exp_ad_of_small_fixed_vector.le).mp exp_ad_of_small_fixed_vector),
      hV.residue_zpow_1 h_loc_12340, β.2.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 ((hV.valuation_eq_one_iff_red_ne_zero h_loc_12340.le).mp h_loc_12340), (hM.par β).2.1, hk, mul_one, sub_self]
  have analytic_at_of_local_condition := (β.2.value_ne_zero_iff_order_eq_zero hC ((hV.valuation_eq_one_iff_red_ne_zero u1.le).mp u1) (.inr triple_sub_one_mul_eq_zero.ge)).mpr triple_sub_one_mul_eq_zero
  have l1 := β.2.vanishing_order_sub_value hC (a := M.red β.1 (c • (a / p) / M.par β ^ k)) (.inr triple_sub_one_mul_eq_zero.ge)
  generalize β.2.val (M.red β.1 (c • (a / p) / M.par β ^ k)) = l at analytic_at_of_local_condition l1
  have lb := b.modular_multiplier_eq_one (inv_ne_zero analytic_at_of_local_condition)
  have mem_span_bounded_kernel_vectors : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero analytic_at_of_local_condition)
  refine ⟨(algebraMap L Ω l⁻¹ * c)⁻¹, k, m, _, inv_ne_zero (mul_ne_zero mem_span_bounded_kernel_vectors c0), com_109, m1,
    hU L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (c • (a / p) / M.par β ^ k)) (fun x hx => ?_)
      (by rw [hV.valuation_smul, lb, u1, one_mul]) ?_, ?_, fun x hx => (dot_product_singleton_words x hx).1⟩
  · rw [Algebra.smul_def, x.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition mem_span_bounded_kernel_vectors,
      x.ord_div hC.intermediate_field_polynomial_condition_holds_6 (smul_ne_zero c0 pair_eq_code_of_equality) (zpow_ne_zero _ x0), Algebra.smul_def,
      x.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition c0, f1 x hx, x.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 x0]
    by_cases hβ : β ∈ S.filtration_data_of_injective_cast
    · simp [exists_uniform_valuation_constant_1 hβ x hx]
    · simp [com_109 hβ]
  · have := β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (β.2.constant_regular_at_place hC.field_algebra_condition l⁻¹) l1
    rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ analytic_at_of_local_condition, map_one, ← hV.reduction_smul_1 lb.le u1.le] at this
  · have := zpow_ne_zero k x0
    rw [hp, smul_div_assoc, smul_smul, mul_smul_comm, inv_smul_smul₀ (mul_ne_zero mem_span_bounded_kernel_vectors c0)]
    field_simp

end w_arith.IntermediateFieldIndependence_2.Local_1
