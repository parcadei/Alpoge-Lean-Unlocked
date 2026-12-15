import P.AdmissibleSubobjectAction_M14858
import P.ValuationEqExpNegOrder_M32220
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset IntermediateField
open scoped NNReal Classical

namespace ValuationFieldTower

theorem le_of_multiplier_le {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : eta_100 y ≤ eta_100 x) : x ≤ y := by
  simp only [eta_100, neg_le_neg_iff] at h
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)).1 h

end ValuationFieldTower

theorem modular_independence_valuation_extension : modular_nonvanishing_condition := by
  intro hC hA hK L Ω _ _ _ t hb N b d exists_normalized_moment_derivative h_le_6417 w hw h_loc_20566
  have hN : ∀ c ∈ N.1, d c ∈ N.1 :=
    ((hK L Ω t hb N).2 d (Or.inr exists_normalized_moment_derivative) fun c => ⟨0, by rw [h_le_6417 c, map_zero]⟩).1
  obtain ⟨h_loc_11649, π, -, -, h_mem_1340, -, h_loc_12275⟩ := (hA.mean L Ω t hb).exists_finsupp_finite_place_exponents N
  have hu : 0 < b.exists_adjoin_coeffs_of_valuation_cover N := ((hA.mean L Ω t hb).eventually_norm_sub_fderiv_le_second_variable N b).1
  have h_loc_4764 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hs : ∀ (c : L) (x : N.1), ((c • x : N.1) : Ω) = algebraMap L Ω c * x := fun c x => by
    rw [← Algebra.smul_def]; rfl
  let D : Derivation L N.1 N.1 := Derivation.mk' ⟨⟨fun a => ⟨d a, hN a a.2⟩, fun a a' =>
    Subtype.ext (map_add d (a : Ω) a')⟩, fun c a => Subtype.ext (by
      change d ((c • a : N.1) : Ω) = ((c • (⟨d a, hN a a.2⟩ : N.1) : N.1) : Ω)
      rw [hs, hs, d.leibniz, h_le_6417, smul_zero, add_zero, smul_eq_mul])⟩ fun a a' => Subtype.ext (by
      change d ((a : Ω) * a') = (a : Ω) * d a' + (a' : Ω) * d a
      rw [d.leibniz, smul_eq_mul, smul_eq_mul])
  let X : Frame L N.1 := ⟨⟨t, h_loc_4764⟩, D, Subtype.ext exists_normalized_moment_derivative⟩
  have h_loc_17076 : ∀ a : N.1, ((X.D a : N.1) : Ω) = d a := fun a => rfl
  obtain ⟨P, hP⟩ : ∃ P, π b = P := ⟨_, rfl⟩
  let w' : N.1 := ⟨w, hw⟩
  have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le w' = 1 := by
    have h1 := h_mem_1340 b w'
    rw [hP] at h1
    rw [show ((w' : N.1) : Ω) = w from rfl, h_loc_20566] at h1
    have h2 : ((P.valuation_pow_degree_le_of_total_degree_le w' : ℝ) - 1) * b.exists_adjoin_coeffs_of_valuation_cover N = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_right hu.ne'
    exact_mod_cast (sub_eq_zero.1 h3)
  obtain ⟨h_loc_8175, hKP⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P h_loc_11950
  have h_ne_zero_621 : d w ≠ 0 := fun h => h_loc_8175 (Subtype.ext (by rw [h_loc_17076]; exact h))
  have hpos : ∀ x : Ω, x ≠ 0 → 0 < b.1 x := fun x hx => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  refine ⟨h_ne_zero_621, ?_, ?_⟩
  · have h1 := h_mem_1340 b (X.D w')
    have h2 := h_loc_12275 X rfl b
    rw [hP] at h1 h2
    rw [h_loc_17076] at h1
    rw [h1, iff_exists_bounded_block_data, ← h2, hKP]
    push_cast; ring
  · intro c hc hc1
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact zero_le
    let c' : N.1 := ⟨c, hc⟩
    have hnc : ∀ c0 : L, w' ≠ algebraMap L N.1 c0 := by
      intro c0 h
      by_cases h0 : c0 = 0
      · rw [h, h0, map_zero, P.valuation_eq_exp_neg_order] at h_loc_11950
        exact absurd h_loc_11950 (by norm_num)
      · rw [h, hC.field_algebra_condition L N.1 P c0 h0] at h_loc_11950
        exact absurd h_loc_11950 (by norm_num)
    obtain ⟨canonical_transform, h_le_1648⟩ := hC.continuous_polynomial_eq L N.1 w' hnc
    have hX := DFunLike.congr_fun (hC.field_algebra_condition_10 L N.1 canonical_transform X.D w' h_le_1648) c'
    rw [Derivation.smul_apply, smul_eq_mul] at hX
    have h_ne_zero_1184 : c' ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    have has_independent_restrictions : P.finrank_le_sum_local_contributions 0 c' := by
      have h1 := h_mem_1340 b c'
      rw [hP] at h1
      have h2 : eta_100 1 ≤ eta_100 (b.1 c) := fin_104 (hpos c hc0) hc1
      rw [multiplier_one] at h2
      change eta_100 (b.1 c) = _ at h1
      rw [h1] at h2
      refine Or.inr ?_
      have : (0 : ℝ) ≤ P.valuation_pow_degree_le_of_total_degree_le c' := by
        by_contra h; nlinarith [not_le.1 h]
      exact_mod_cast this
    have hmem : canonical_transform c' ∈ P.R := by
      have := (hC.field_finset_condition L N.1 P w' (canonical_transform.restrictScalars ℤ) 0 h_loc_11950 fun c0 => by
        change canonical_transform (algebraMap L N.1 c0) = _
        rw [canonical_transform.map_algebraMap, Derivation.zero_apply, map_zero]).1
      refine this.2 ?_ c' ((hC.field_algebra_condition_4 L N.1 P c').2 has_independent_restrictions)
      change canonical_transform w' ∈ P.R
      rw [h_le_1648]; exact P.R.one_mem
    by_cases hz : canonical_transform c' = 0
    · rw [hz, mul_zero] at hX
      have : d c = 0 := by rw [← h_loc_17076 c']; exact congrArg Subtype.val hX
      rw [this, map_zero]; exact zero_le
    have h_le_5501 := (hC.field_algebra_condition_4 L N.1 P (canonical_transform c')).1 hmem
    rw [P.filtration_iff_le_valuation hz] at h_le_5501
    have h_loc_22980 : X.D c' ≠ 0 := by rw [hX]; exact mul_ne_zero h_loc_8175 hz
    have hdc : d c ≠ 0 := fun h => h_loc_22980 (Subtype.ext (by rw [h_loc_17076]; exact h))
    apply ValuationFieldTower.le_of_multiplier_le (hpos _ hdc) (hpos _ h_ne_zero_621)
    have h1 := h_mem_1340 b (X.D c')
    have h2 := h_mem_1340 b (X.D w')
    rw [hP] at h1 h2
    rw [h_loc_17076] at h1 h2
    rw [h1, h2, hX, hC.intermediate_field_polynomial_condition_holds_6 L N.1 P _ _ h_loc_8175 hz]
    push_cast
    have h3 : (0 : ℝ) ≤ (P.valuation_pow_degree_le_of_total_degree_le (canonical_transform c') : ℝ) := by exact_mod_cast h_le_5501
    nlinarith

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
