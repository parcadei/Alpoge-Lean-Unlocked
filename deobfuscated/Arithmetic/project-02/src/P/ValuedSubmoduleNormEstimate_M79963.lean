import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem valued_submodule_norm_estimate : finite_family_rank_condition := by
  intro G L Ω F _ _ _ _ _ _ t hB X b
  refine ⟨fun w z h => ?_, fun S V hV i => ?_⟩
  · have hz : X.D z ≠ 0 := by
      obtain ⟨D, hD⟩ := G.has_100.continuous_polynomial_eq Ω F z fun e he => by
        have := (h e).2
        rw [he, sub_self, map_zero] at this
        exact absurd (this ▸ le_max_left _ _) (by simp)
      intro h0
      rw [G.has_100.field_algebra_condition_10 Ω F X.D D X.x X.hD] at hD
      simp [h0] at hD
    refine ⟨hz, fun f => ?_⟩
    rw [div_eq_inv_mul]
    exact (G.pow_dvd_of_mem_sup_span L Ω F t hB b w z h).2.1 (((X.D z)⁻¹ • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hz]) f
  · have analytic_coordinates_of_denominator_ne_zero : ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → IntegralValuationPresentation b.1 (V.v i) f := by
      intro f hf hn c
      refine ⟨hV.ext i c, ?_⟩
      rcases le_or_gt (b.1 c) 1 with hc | hc
      · obtain ⟨l, hl⟩ := (G.valuation_group_data.mean L Ω t hB).residue b c hc
        have hc' : V.v i (algebraMap Ω F c) ≤ 1 := by rwa [hV.ext]
        rw [max_eq_left hc, hV.valuation_eq_one_iff_red_ne_zero (hV.valuation_sub_le_one hf hc'), hV.red_sub hf hc',
          hV.reduction_eq_of_close (b.valuation_algebra_map_le_one l) hl]
        exact sub_ne_zero.2 (hn l)
      · rw [max_eq_right hc.le, Valuation.map_sub_eq_of_lt_right, hV.ext]
        rw [hV.ext]
        exact hf.trans_lt hc
    have first := analytic_coordinates_of_denominator_ne_zero _ (hV.frame i).1 fun c h => by
      have := (S.X i).hD
      rw [← (hV.frame i).2, h] at this
      simp at this
    exact ⟨first, (G.pow_dvd_of_mem_sup_span L Ω F t hB b _ _ first).1, analytic_coordinates_of_denominator_ne_zero⟩

end w_arith.IntermediateFieldIndependence_2.Local_1
