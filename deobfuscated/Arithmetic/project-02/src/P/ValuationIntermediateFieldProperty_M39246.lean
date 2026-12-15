import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem valuation_intermediate_field_property : valued_intermediate_field_comparison := by
  intro hB hS hE L Ω K _ _ _ _ _ t x ht hx Y _ _ Λ ν U hI hpos
  obtain ⟨hA, hIn⟩ := hI
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht Y Y Y
  have hr : finrank Ω U ≠ 0 := by
    intro h0
    have wed_100 : ∀ b : AbsoluteValueExtensionPoint L t, compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates U) = 1 := by
      intro b
      have : IsEmpty (Fin (finrank Ω U)) := by rw [h0]; infer_instance
      simp [compact_chart_density_gluing]
    have h1 : weighted_subspace_height ν U = 0 := by
      simp only [weighted_subspace_height, wed_100, multiplier_one]
      exact hM.valuation_extension_condition_77.exists_bounded_local_ideal_expansion
    linarith
  have eva_108 : U ≠ ⊥ := by
    rintro rfl
    exact hr (finrank_bot Ω Y)
  have h_loc_24420 : (0 : ℝ) < finrank Ω U := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hq : 0 < weighted_subspace_height ν U / finrank Ω U := div_pos hpos h_loc_24420
  obtain ⟨v, hvU, height_cons_one_le_sum, h_loc_15804⟩ := hD.small ν U (weighted_subspace_height ν U / finrank Ω U / 2) hA eva_108 (by linarith)
  obtain ⟨h_gt_6, -⟩ := hD.line ν U v hA hvU height_cons_one_le_sum
  obtain ⟨a, ha0, hab⟩ :=
    hS L Ω t ht (fun b => eta_100 (ν b v)) h_gt_6 (by unfold bivariate_polynomial_size at h_loc_15804; linarith)
  refine ⟨a • v, smul_ne_zero ha0 height_cons_one_le_sum, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := hE L Ω t ht (V.comap (algebraMap Ω K)) (fun c => hV c)
  refine hIn b V (fun c hc => hb c hc) (a • v) (U.smul_mem a hvU) ?_
  rw [period_pair_smul_1 (hA.1 b) a hvU]
  have key : 0 ≤ eta_100 (b.1 a) + eta_100 (ν b v) := hab b
  by_cases h0 : ν b v = 0
  · simp [h0]
  have ha' : b.1 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  rw [← val_131 ha' h0] at key
  rw [← not_lt]
  intro hlt
  have : 0 < Real.log ((b.1 a * ν b v : ℝ≥0) : ℝ) := Real.log_pos (by exact_mod_cast hlt)
  simp only [eta_100] at key
  linarith

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
