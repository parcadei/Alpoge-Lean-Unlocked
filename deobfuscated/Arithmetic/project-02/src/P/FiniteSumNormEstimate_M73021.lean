import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open scoped NNReal Classical

theorem finite_sum_norm_estimate : valued_extension_conjecture := by
  intro hG L Ω F _ _ _ _ _ b hb x B p w hp hx hf
  have hw : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hf c).1
  have hxp : ∀ π : Ω × Ω, x - algebraMap Ω F (p π) ≠ 0 := fun π h => hx (p π) (sub_eq_zero.1 h)
  have hwx : ∀ π : Ω × Ω, 0 < w (x - algebraMap Ω F (p π)) := fun π => by
    simpa [pos_iff_ne_zero] using hxp π
  have hwp : ∀ π : Ω × Ω, w (pair_transform x p π) = b (π.2 - π.1) / w (x - algebraMap Ω F (p π)) := fun π => by
    simp only [pair_transform, map_div₀, hw]
  have hf1 : w (∑ π ∈ B.offDiag, pair_transform x p π) = 1 := by simpa using (hf 0).2
  by_cases h1 : ∃ π ∈ B.offDiag, w (x - algebraMap Ω F (p π)) < b (π.2 - π.1)
  · exfalso
    obtain ⟨π, hπ, hlt⟩ := h1
    have h_loc_15676 : 1 < w (pair_transform x p π) := by
      rw [hwp, one_lt_div (hwx π)]
      exact hlt
    have h_loc_18716 : ∀ π' ∈ B.offDiag.erase π, w (pair_transform x p π') ≤ 1 := by
      intro π' h'
      obtain ⟨eva_108, h'⟩ := Finset.mem_erase.1 h'
      have f1 := hp.nonproportional_of_distinct_unit_residues π hπ π' h' eva_108.symm
      have f2 := hp.nonproportional_of_distinct_unit_residues π' h' π hπ eva_108
      rw [b.map_sub_swap (p π')] at f2
      have e1 : x - algebraMap Ω F (p π') = (x - algebraMap Ω F (p π)) + algebraMap Ω F (p π - p π') := by
        rw [map_sub]; ring
      have hlt' : w (x - algebraMap Ω F (p π)) < w (algebraMap Ω F (p π - p π')) := by
        rw [hw]; exact hlt.trans_le f1
      have e2 : w (x - algebraMap Ω F (p π')) = b (p π - p π') := by
        rw [e1, w.map_add_eq_of_lt_right hlt', hw]
      rw [hwp, div_le_one₀ (hwx π'), e2]
      exact f2
    have h_mem_588 : w (∑ π' ∈ B.offDiag.erase π, pair_transform x p π') < w (pair_transform x p π) :=
      (w.map_sum_le h_loc_18716).trans_lt h_loc_15676
    rw [← Finset.add_sum_erase _ _ hπ, w.map_add_eq_of_lt_left h_mem_588] at hf1
    exact (ne_of_gt h_loc_15676) hf1
  · push Not at h1
    have hle : ∀ π ∈ B.offDiag, w (pair_transform x p π) ≤ 1 := fun π hπ => by
      rw [hwp, div_le_one₀ (hwx π)]
      exact h1 π hπ
    by_contra hno
    push Not at hno
    have hcong : ∀ π ∈ B.offDiag, ∃ l : L, w (pair_transform x p π - algebraic_relation_of_cofinite_specializations Ω l) < 1 := by
      intro π hπ
      by_contra hn
      push Not at hn
      have hB := Finset.mem_offDiag.1 hπ
      have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 hB.2.2.symm
      have hbc : 0 < b (π.2 - π.1) := by simpa [pos_iff_ne_zero] using hc
      have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
      have hg : IntegralValuationPresentation b w (pair_transform x p π) :=
        ((hG L Ω F b hb w (pair_transform x p π)).1 hw).2 ⟨hle π hπ, fun l => not_lt.2 (hn l)⟩
      have hg2 := ((hG L Ω F b hb w _).2 hg).2.1
      have he : b ((p π - π.1) / (π.2 - π.1)) ≤ 1 := by
        rw [map_div₀, hp.valuation_eq_one_and_power_bound π hπ, div_self hbc.ne']
      have hg3 := ((hG L Ω F b hb w _).2 hg2).2.2.2 1 _ (by simp) he
      apply hno π hπ
      convert hg3 using 1
      simp only [scaled_ball_mean_le_integral, pair_transform, map_one, one_mul, inv_div, map_div₀, map_sub]
      field_simp
      ring
    let l : Ω × Ω → L := fun π => if h : π ∈ B.offDiag then Classical.choose (hcong π h) else 0
    have hl : ∀ π ∈ B.offDiag, w (pair_transform x p π - algebraic_relation_of_cofinite_specializations Ω (l π)) < 1 := fun π hπ => by
      simp only [l, dif_pos hπ]
      exact Classical.choose_spec (hcong π hπ)
    have e1 : (∑ π ∈ B.offDiag, pair_transform x p π) - algebraic_relation_of_cofinite_specializations Ω (∑ π ∈ B.offDiag, l π) =
        ∑ π ∈ B.offDiag, (pair_transform x p π - algebraic_relation_of_cofinite_specializations Ω (l π)) := by
      simp only [algebraic_relation_of_cofinite_specializations, map_sum, Finset.sum_sub_distrib]
    have hsum : w ((∑ π ∈ B.offDiag, pair_transform x p π) - algebraic_relation_of_cofinite_specializations Ω (∑ π ∈ B.offDiag, l π)) < 1 := by
      rw [e1]; exact w.map_sum_lt one_ne_zero hl
    have hgf := (((hG L Ω F b hb w _).1 hw).1 hf).2 (∑ π ∈ B.offDiag, l π)
    exact hgf hsum

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
