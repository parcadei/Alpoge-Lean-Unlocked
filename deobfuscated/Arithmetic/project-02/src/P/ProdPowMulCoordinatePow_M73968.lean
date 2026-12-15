import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ResidueCongrMul_M50120

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField

theorem prod_pow_mul_coordinate_pow : bounded_valuations_of_tower_hypotheses := by
  intro hc hL hR _ _ hS L Ω _ _ _ t hb a ha
  obtain ⟨N, -, haN, -⟩ := hL L Ω t hb IterateUpperBound.box_parametrization_bot {a}
  obtain ⟨hme_108, π, hπ⟩ := hR L Ω t hb N
  have := hme_108
  have h_loc_11950 := hπ.2.2
  set a' : N.1 := ⟨a, haN a (Finset.mem_singleton_self a)⟩
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  set ψ : Place_1 L N.1 →₀ ℝ := (hol_100 L a').mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero with hψ
  have h_loc_24996 : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 a)) = fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N := by
    funext b
    rw [hψ, Finsupp.mapRange_apply, holomorphic_order_eq_valuation_exponent hc.algebraic_relation ha', ← h_loc_11950 b a']
  obtain ⟨h_gt_6, h_loc_21451⟩ := hS L Ω t hb N π hπ ψ
  rw [h_loc_24996]
  refine ⟨h_gt_6, ?_⟩
  rw [h_loc_21451]
  have hsum : ψ.sum (fun _ x => x) = ((hol_100 L a').finrank_adjoin_le_card_of_galois_labels : ℝ) := by
    rw [hψ, Finsupp.sum_mapRange_index (fun _ => rfl), CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum, Finsupp.sum,
      Int.cast_sum]
  rw [hsum, hc.algebra_condition_12 L N.1 a' ha']
  simp

end w_arith.IntermediateFieldIndependence_2
