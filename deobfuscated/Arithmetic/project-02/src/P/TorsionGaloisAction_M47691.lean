import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem torsion_galois_action_1 : finite_spanning_family_condition := by
  intro G L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.has_100
  have hR := G.valuation_group_data.mean L Ω t hB
  have hV := hM.toCompatibleValuationReductions
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have v1 : ∀ β, M.v β.1 (M.par β) = 1 := fun β => (hV.valuation_eq_one_iff_red_ne_zero (hM.par β).1.2.1).mpr fun h => by
    have := (hM.par β).2.1
    rw [h, Place_1.valuation_eq_exp_neg_order] at this
    exact zero_ne_one this
  have v2 : ∀ β c, M.par β * M.par (S.adj_100 β) = algebraMap Ω F c → M.v (S.adj_100 β).1 (M.par β) = b.1 c := by
    intro β c h
    rw [← hV.ext (S.adj_100 β).1, ← h, map_mul, v1, mul_one]
  have reg : ∀ β ξ x, M.Over x β → x.finrank_le_sum_local_contributions 0 (M.par β - algebraMap Ω F ξ) := fun β ξ x hx =>
    x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 ((hM.par β).1.1 x hx) (x.constant_regular_at_place hC.field_algebra_condition _)
  have exi_138 : ∀ (γ : S.monodromy_comparison_condition) (a : F) (ξ : Ω), ξ ≠ 0 → M.v γ.1 (ξ⁻¹ • a) ≤ 1 → γ.2.finrank_le_sum_local_contributions 1 (M.red γ.1 (ξ⁻¹ • a)) →
      M.v γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ)) = 1 ∧
        γ.2.valuation_pow_degree_le_of_total_degree_le (M.red γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ))) = 0 := by
    intro γ a ξ h0 h1 h2
    have e : (-ξ⁻¹) • (a - algebraMap Ω F ξ) = 1 - ξ⁻¹ • a := by
      rw [neg_smul, smul_sub, neg_sub, Algebra.smul_def ξ⁻¹ (algebraMap Ω F ξ), ← map_mul, inv_mul_cancel₀ h0, map_one]
    have h3 : γ.2.finrank_le_sum_local_contributions 1 (M.red γ.1 (1 - ξ⁻¹ • a) - 1) := by
      rw [hV.red_sub (map_one _).le h1, hV.pow_succ_le_sup, sub_sub_cancel_left]
      exact γ.2.local_bound_neg hC.intermediate_field_polynomial_condition_holds_6 h2
    rw [e]
    exact ⟨(hV.valuation_eq_one_iff_red_ne_zero (hV.valuation_sub_le_one (map_one _).le h1)).mpr (γ.2.ne_zero_of_congruent_one hC h3),
      γ.2.order_eq_zero_of_congr_one hC h3⟩
  have lie_102 : ∀ β ξ (c : Ω), (β ∈ S.filtration_data_of_injective_cast → M.v (S.adj_100 β).1 (M.par β) < b.1 ξ) →
      M.v β.1 (c • (M.par β - algebraMap Ω F ξ)) = 1 →
      M.lie_102 β (M.par β - algebraMap Ω F ξ) = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c • (M.par β - algebraMap Ω F ξ))) := by
    intro β ξ c h hc
    by_cases hβ : β ∈ S.filtration_data_of_injective_cast
    · have hp : 0 < b.1 ξ := zero_le.trans_lt (h hβ)
      have h1 : M.v (S.adj_100 β).1 (ξ⁻¹ • M.par β) < 1 := by
        rw [hV.valuation_smul, map_inv₀, inv_mul_lt_one₀ hp]
        exact h hβ
      obtain ⟨h2, h3⟩ := exi_138 (S.adj_100 β) (M.par β) ξ ((map_ne_zero _).mp hp.ne') h1.le
        (.inl ((hV.ad_mul_vec_eq_zero_map _ _ h1.le).mpr h1))
      have := hM.slope β _ c _ hc h2
      rwa [h3, ite_self, add_zero] at this
    · have := hM.slope β _ c c hc (by rwa [S.not_mem_iff_fixed.mp hβ])
      rwa [if_neg hβ, add_zero] at this
  have small : ∀ β x, M.Over x β → b.1 (x.val (M.par β)) < 1 := by
    intro β x hx
    by_contra h
    rw [not_lt] at h
    have hp := zero_lt_one.trans_le h
    have h0 : b.1 (x.val (M.par β))⁻¹ ≤ 1 := by rwa [map_inv₀, inv_le_one₀ hp]
    obtain ⟨l, hl⟩ := hR.residue b _ h0
    obtain ⟨h2, h3⟩ := exi_138 β (M.par β) _ ((map_ne_zero _).mp hp.ne') (by rwa [hV.valuation_smul, v1, mul_one]) (by
      rw [Algebra.smul_def, hV.reduce_prime_pow_mul _ _ _ ((hV.ext _ _).le.trans h0) (v1 β).le,
        hV.reduction_eq_of_close (b.valuation_algebra_map_le_one l) hl]
      exact zero_add (1 : ℤ) ▸ β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (β.2.constant_regular_at_place hC.field_algebra_condition l) (.inr (hM.par β).2.1.ge))
    have h4 := lie_102 β _ _ (fun hβ => by
      obtain ⟨c, -, hc, hxy⟩ := (hM.par β).2.2 hβ
      exact (v2 β c hxy).trans_lt (hc.trans_le h)) h2
    have a0 := right_ne_zero_of_smul (nz h2)
    have h5 := M.order_le_fiber_bound hC a0 (reg β _) hx
    have abv_100 := (x.vanishing_order_sub_value hC ((hM.par β).1.1 x hx)).resolve_left a0
    omega
  intro β
  have one : ∀ ξ, M.AdjointInvariantProjector b.1 β ξ → M.par β - algebraMap Ω F ξ ≠ 0 ∧ M.lie_102 β (M.par β - algebraMap Ω F ξ) = 1 := by
    intro ξ h
    have h1 : M.v β.1 (algebraMap Ω F ξ) < 1 := (hV.ext _ _).trans_lt h.1
    have h2 : M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) := by
      rw [hV.red_sub (v1 β).le h1.le, (hV.ad_mul_vec_eq_zero_map _ _ h1.le).mpr h1, sub_zero]
    have h3 := (hV.valuation_eq_one_iff_red_ne_zero (hV.valuation_sub_le_one (v1 β).le h1.le)).mpr (h2 ▸ (hV.valuation_eq_one_iff_red_ne_zero (v1 β).le).mp (v1 β))
    exact ⟨nz h3, by rw [lie_102 β ξ 1 h.2 (by rwa [one_smul]), one_smul, h2, (hM.par β).2.1]⟩
  have first : ∀ x, M.Over x β → M.AdjointInvariantProjector b.1 β (x.val (M.par β)) ∧
      x.valuation_pow_degree_le_of_total_degree_le (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 := by
    intro x hx
    have hm : M.AdjointInvariantProjector b.1 β (x.val (M.par β)) := ⟨small β x hx, fun hβ => by
      obtain ⟨c, hc0, -, hxy⟩ := (hM.par β).2.2 hβ
      have hx' := M.over_transform_iff.mpr hx
      have h1 := x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ((hM.par β).1.1 x hx) ((hM.par _).1.1 x hx')
      rw [hxy, x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31] at h1
      rw [v2 β c hxy, h1, map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr (left_ne_zero_of_mul (h1 ▸ hc0))))
        (small _ x hx')⟩
    obtain ⟨a0, a1⟩ := one _ hm
    exact ⟨hm, le_antisymm (a1 ▸ M.order_le_fiber_bound hC a0 (reg β _) hx)
      ((x.vanishing_order_sub_value hC ((hM.par β).1.1 x hx)).resolve_left a0)⟩
  refine ⟨first, fun ξ hξ => ?_, v1 β, fun hβ => ?_⟩
  · obtain ⟨a0, a1⟩ := one ξ hξ
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.valuation_pow_degree_le_of_total_degree_le (M.par β - algebraMap Ω F ξ) ≠ 0 := by
      by_contra h
      have := (M.fiber_bound_eq_zero_iff hC a0 (reg β ξ)).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    have mixed_anticommutator_eq_scaled_delta := (reg β ξ y hy).resolve_left a0
    refine ⟨y, ⟨hy, y.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (.inr (by omega))⟩, ?_⟩
    rintro x ⟨hx, rfl⟩
    by_contra eva_108
    have x1 := (first x hx).2
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := {x, y}) (t := (hC.algebraic_relation Ω F _ a0).toFinset)
      (f := fun z => if M.Over z β then z.valuation_pow_degree_le_of_total_degree_le (M.par β - algebraMap Ω F (x.val (M.par β))) else 0)
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [x1]
        · simpa [Finset.mem_singleton.mp hz] using hy0)
      fun z _ _ => M.conditional_order_nonneg (reg β _) a0 z
    rw [← M.sum_over_fiber hC β a0, Finset.sum_pair eva_108, if_pos hx, if_pos hy] at hs
    omega
  · obtain ⟨c, hc0, hc, hxy⟩ := (hM.par β).2.2 hβ
    have h1 := v2 (S.adj_100 β) c (by rwa [S.pointwise_refl_eq_1, mul_comm])
    unfold AnalyticLocalSection.sum_nat_abs_coeff_le
    rw [h1, v2 β c hxy]
    exact ⟨(ratio_multiplier_pos_iff ((map_ne_zero _).mpr hc0)).mpr hc, rfl⟩

end w_arith.IntermediateFieldIndependence_2.Local_1
