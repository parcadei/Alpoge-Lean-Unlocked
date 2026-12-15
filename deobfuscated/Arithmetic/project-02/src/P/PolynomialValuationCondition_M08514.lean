import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem polynomial_valuation_condition_18 : polynomial_valuation_bound_1 := by
  intro cl hm hR L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd n μ hn hμ
  obtain ⟨hl, hch⟩ := hm.chains L Ω F t ht hg X b S M hM hB β hβ
  obtain ⟨com_102, hcusp, hgen, -⟩ := hm.skel L S
  have ind_103 : β ∈ S.filtration_data_of_injective_cast := (Finset.mem_filter.1 hβ).1
  have bounded_field_representation_one : ∀ P : Place_1 L (S.K β.1), ⟨β.1, P⟩ ∈ S.filtration_data_of_injective_cast → P = β.2 := by
    intro P hP
    have wed_100 : S.val β.1 = 1 := by
      have := com_102 β.1
      rw [hd, h1] at this
      omega
    have := Finset.card_le_one.1 wed_100.le ⟨β.1, P⟩ (Finset.mem_filter.2 ⟨hP, rfl⟩) β (Finset.mem_filter.2 ⟨ind_103, rfl⟩)
    exact eq_of_heq (Sigma.mk.inj (this.trans (Sigma.eta β).symm)).2
  refine ⟨n • (S.X β.1).K + Finsupp.single β.2 (n + ⌊eta_100 μ / M.value_direct_sum_ge_log_card β⌋), ?_, fun q hq wed_100 hle => ?_⟩
  · rw [support_partial_degree_add, galois_rank_mul, weight_single_1, cl.algebraic_extension_condition_2, h1]
    push_cast
    have := (le_div_iff₀ hl).1 (Int.floor_le (eta_100 μ / M.value_direct_sum_ge_log_card β))
    linarith
  · obtain ⟨hreg, -, hc⟩ := hch n hn q hq wed_100
    have red := (hR L Ω F t ht hg X b S M hM).2 n β.1
    have eva_108 : M.cusp_norm_bounds X n q β.1 ≠ 0 := (red.2.2.1 q wed_100.le).2 wed_100
    have hpos : frame_valuation X n b.1 q ≠ 0 := fun h0 => by
      have := (red.2.2.2.1 hn).2 q hq
      rw [wed_100, h0] at this
      simp at this
    have h2 := subspace_measure_nonneg_1 hle
    rw [val_131 hμ hpos] at h2
    rw [cl.algebraic_extension_condition_1]
    intro P
    by_cases hP : P = β.2
    · subst hP
      right
      have h3 : -β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q β.1 * S.gen β ^ n) ≤ ⌊eta_100 μ / M.value_direct_sum_ge_log_card β⌋ := by
        rw [Int.le_floor, le_div_iff₀ hl]
        push_cast
        linarith
      rw [cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ eva_108 (zpow_ne_zero _ (hgen β).1), Place_1.valuation_exponent_zpow_1 _ cl.intermediate_field_polynomial_condition_holds_6 (hgen β).1, (hgen β).2,
        hcusp, if_pos ind_103] at h3
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same]
      linarith
    · have := hreg P fun h => hP (bounded_field_representation_one P h)
      simpa [Finsupp.single_apply, Ne.symm hP] using this

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
