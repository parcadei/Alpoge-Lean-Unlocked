module
public import P.CurveLinearIndependenceCondition_M91306

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real CongruenceSubgroup

private theorem complex_height_integer_curve (W : WeierstrassCurve ℤ) :
    complex_curve_height (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [complex_curve_height, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem complex_curve_height_map_int_pos_of_disc_ne_zero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < complex_curve_height (W.map (Int.castRingHom ℂ)) := by
  rw [complex_height_integer_curve]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom]
  by_cases h4 : W.c₄ = 0
  · have abv_100 : W.c₆ ≠ 0 := by
      intro abv_100
      apply hΔ
      have h := W.c_relation
      rw [h4, abv_100] at h
      norm_num at h
      exact h
    have h_ne_zero_575 : (W.c₆ : ℝ) ≠ 0 := by exact_mod_cast abv_100
    exact lt_max_of_lt_right (by positivity)
  · have h_loc_2751 : (W.c₄ : ℝ) ≠ 0 := by exact_mod_cast h4
    exact lt_max_of_lt_left (pow_pos     (abs_pos.mpr h_loc_2751) 3)

private theorem real_period_or_nonzero_lattice_witness (h_inj_100 : two_cubic_hypothesis) (hSP : sharp_szpiro_conjecture)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} (hΔ : W.Δ ≠ 0)
    (hL : is_period_pair (W.map (Int.castRingHom ℂ)) L) {Ω : ℝ}
    (h_mem_2487 : Ω = real_curve_invariant (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) :
    1 / 3 ≤ complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω := by
  have h_lt_1189 := complex_curve_height_map_int_pos_of_disc_ne_zero W hΔ
  set S := complex_curve_height (W.map (Int.castRingHom ℂ)) with hS
  have scaled_root_bound : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos h_lt_1189 _
  have hneg : S ^ (-(1 / 12 : ℝ)) = (S ^ (1 / 12 : ℝ))⁻¹ := Real.rpow_neg h_lt_1189.le _
  have hei_109 : 1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹ ≤ Ω := by
    rcases h_mem_2487 with rfl | ⟨ω, hω, h_loc_968, rfl⟩
    · have h_ne_zero_1093 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ]
        simpa using hΔ
      have h := h_inj_100 _ h_ne_zero_1093
      rwa [← complex_height_integer_curve W, ← hS, hneg] at h
    · have h := hSP _ L hL ω hω h_loc_968
      rw [hneg] at h
      have hinv : 0 ≤ (S ^ (1 / 12 : ℝ))⁻¹ := inv_nonneg.mpr scaled_root_bound.le
      linarith
  calc (1 / 3 : ℝ) = S ^ (1 / 12 : ℝ) * (1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹) := by
        rw [mul_left_comm, mul_inv_cancel₀ scaled_root_bound.ne', mul_one]
    _ ≤ S ^ (1 / 12 : ℝ) * Ω := mul_le_mul_of_nonneg_left hei_109 scaled_root_bound.le

theorem complex_weierstrass_independence : weierstrass_independence_condition_3 := by
  intro h_mem_2554 hCoeff h_arg_4630 h_inj_100 hSP r δ hδ
  obtain ⟨C, hC⟩ := h_arg_4630 r δ hδ
  refine ⟨3 * max C 0, ?_⟩
  intro W L M f G θ h_mem_328 hG hadm Ω h_mem_2487
  obtain ⟨hΔ, stable_subspace_of_commuting_span, hL, hM, hf⟩ := h_mem_328
  have hE := h_mem_2554 W hΔ stable_subspace_of_commuting_span
  have hbound := hC M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hadm
  have h_loc_5995 := real_period_or_nonzero_lattice_witness h_inj_100 hSP hΔ hL h_mem_2487
  have h_lt_833 : 0 ≤ (M : ℝ) ^ (θ + δ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hK : 0 ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right C 0)) h_lt_833
  calc ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ) := hbound
    _ ≤ max C 0 * (M : ℝ) ^ (θ + δ) := mul_le_mul_of_nonneg_right (le_max_left C 0) h_lt_833
    _ = 3 * max C 0 * (M : ℝ) ^ (θ + δ) * (1 / 3) := by ring
    _ ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) *
          (complex_curve_height (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω) :=
        mul_le_mul_of_nonneg_left h_loc_5995 hK
    _ = _ := by ring

end Corollaries_1
