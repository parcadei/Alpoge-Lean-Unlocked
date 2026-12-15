module

public import P.AffineChartToSections_M13684

public section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain

variable {g : ℕ}

private theorem finite_valuation_ne_one_2 {L : Type} [Field L] [NumberField L] {c : L}
    (hc : c ≠ 0) : {w : HeightOneSpectrum (𝓞 L) | w.valuation L c ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) c).union
    (HeightOneSpectrum.Support.finite (𝓞 L) c⁻¹)).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne hw with h | h
  · exact Or.inr (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc, h⟩)
  · exact Or.inl h

private theorem normalized_log_eq_zero_of_unit {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {c : L} (h : w.valuation L c = 1) :
    normalizedLogAbs_1 w w c = 0 := by
  simp [normalizedLogAbs_1, placeOrder_1, h]

theorem number_field_real_bound_2 : finite_support_local_height_contribution (g := g) := by
  intro L K _ _ _ _ m ⟨c, hc, hbound⟩ h_loc_11972
  refine ((finite_valuation_ne_one_2 hc).union (Filter.eventually_cofinite.1 h_loc_11972)).subset ?_
  intro w hw
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  have hle := hbound w
  rw [normalized_log_eq_zero_of_unit h.1, EReal.coe_zero] at hle
  exact hw (le_antisymm hle h.2)

end w_arith.AbelianHeights_1
