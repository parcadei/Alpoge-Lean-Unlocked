import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem polynomial_valuation_estimate_7 : valued_polynomial_condition_7 := by
  intro cl hK derivation_mem_2 hL k F _ _ _ _ X i s hs
  have hM := cl.intermediate_field_polynomial_condition_holds_6
  have hloc := (hK k F X).1
  have first : ∀ (P : Place_1 k F) (e e' : ℤ), s ∈ box (exists_column_choice_for_det_product P e) (exists_column_choice_for_det_product P e') →
      P.finrank_le_sum_local_contributions (e + e' - i * X.K P) (exists_congruent_lift_of_small_coordinates X.D i s) := by
    intro P e e' height_bound_scaled_monomial
    obtain ⟨z, hz⟩ := cl.algebraic_extension_condition_3 k F P
    have h_loc_8439 : z ≠ 0 := fun h => by
      rw [h, Place_1.valuation_eq_exp_neg_order] at hz
      exact zero_ne_one hz
    obtain ⟨hDz, hKP⟩ := X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 P hz
    obtain ⟨wed_100, heq⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs
    have ten_101 : ∀ n : ℤ, P.finrank_le_sum_local_contributions (-n) (z ^ (-n)) := fun n => Or.inr (by rw [P.valuation_exponent_zpow_1 hM h_loc_8439, hz]; simp)
    have h_mem_599 : ((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s ∈ box (exists_column_choice_for_det_product P 0) (exists_column_choice_for_det_product P 0) := by
      refine tmul_mul_mem_box (fun f hf => ?_) (fun f hf => ?_) height_bound_scaled_monomial
      · rw [hloc] at hf ⊢
        simpa using P.place_bound_const_mul hM (ten_101 e) hf
      · rw [hloc] at hf ⊢
        simpa using P.place_bound_const_mul hM (ten_101 e') hf
    have hreg : P.finrank_le_sum_local_contributions 0 (exists_congruent_lift_of_small_coordinates ((X.D z)⁻¹ • X.D) i (((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s)) := by
      refine box_induction (p := fun t => P.finrank_le_sum_local_contributions 0 (exists_congruent_lift_of_small_coordinates ((X.D z)⁻¹ • X.D) i t)) (fun f hf g hg => ?_)
        (fun a b ha hb => ?_) h_mem_599
      · rw [tensor_iterate_apply]
        rw [hloc] at hf hg
        simpa using P.place_bound_const_mul hM hf (((derivation_mem_2 k F X P z hz).2 g hg).1 i)
      · rw [map_add]
        exact cl.to_add_valuation_1 k F P 0 _ _ ha hb
    rw [heq] at hreg
    by_cases hg0 : exists_congruent_lift_of_small_coordinates X.D i s = 0
    · rw [hg0]
      exact P.local_contribution_bound_zero _
    · refine Or.inr ?_
      have hw0 : (X.D z)⁻¹ ≠ 0 := inv_ne_zero hDz
      have h2 : z ^ (-e) * z ^ (-e') ≠ 0 := mul_ne_zero (zpow_ne_zero _ h_loc_8439) (zpow_ne_zero _ h_loc_8439)
      have h3 : z ^ (-e) * z ^ (-e') * (X.D z)⁻¹ ^ i ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hw0)
      have height_bound_prod := (P.filtration_iff_le_valuation (mul_ne_zero h3 hg0)).1 hreg
      rw [hM k F P _ _ h3 hg0, hM k F P _ _ h2 (pow_ne_zero _ hw0),
        hM k F P _ _ (zpow_ne_zero _ h_loc_8439) (zpow_ne_zero _ h_loc_8439), P.valuation_exponent_zpow_1 hM h_loc_8439, P.valuation_exponent_zpow_1 hM h_loc_8439,
        P.valuation_exponent_pow hM hw0, P.valuation_exponent_inv_3 hM hDz, hz] at height_bound_prod
      rw [hKP]
      linarith
  refine ⟨first, fun E E' height_bound_scaled_monomial => ?_⟩
  rw [cl.algebraic_extension_condition_1]
  intro P
  have hLE := ((hK k F X).2 E).1
  have h_loc_18201 := ((hK k F X).2 E').1
  have hb : s ∈ box (exists_column_choice_for_det_product P (-E P)) (exists_column_choice_for_det_product P (-E' P)) :=
    box_mono_2 (by rw [hLE]; exact iInf_le _ P) (by rw [h_loc_18201]; exact iInf_le _ P) height_bound_scaled_monomial
  refine P.place_order_antitone (le_of_eq ?_) (first P _ _ hb)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
