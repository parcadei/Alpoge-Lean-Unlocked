module
public import P.LinearIndependenceBound_M54080

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem level_rpow_bound {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, zero_dvd_iff] at hNM
      omega
    · exact h
  have hle : M ≤ 2 ^ 12 * 3 ^ 3 * N := Nat.le_of_dvd (by positivity) hMN
  have h_loc_46 : (M : ℝ) ≤ (2 : ℝ) ^ 12 * 3 ^ 3 * N := by exact_mod_cast hle
  calc (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3 * N) ^ s := rpow_le_rpow (Nat.cast_nonneg _) h_loc_46 hs
    _ = ((2 : ℝ) ^ 12 * 3 ^ 3) ^ s * (N : ℝ) ^ s := mul_rpow (by positivity) (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hsS)
        (rpow_nonneg (Nat.cast_nonneg _) _)

private theorem exists_matching_cusp_form (hU : sharp_szpiro_conjecture_4) (hE : weierstrass_analytic_condition)
    (hF : weierstrass_uniformity) (hC : weierstrass_analytic_condition_2) (hL : weierstrass_height_condition_4) (hMod : curve_polynomial_hypothesis)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal_1 W) :
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2), cusp_form_matches_curve W L f ∧
      cusp_form_condition f ∧ weierstrass_conductor_1 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * weierstrass_conductor_1 W := by
  have h_ne_zero_745 : (W.baseChange ℚ).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have h_loc_13141 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  obtain ⟨M, f, hM, hf, hfr⟩ := hMod _ h_ne_zero_745
  obtain ⟨L, h_loc_12504⟩ := hU _ h_loc_13141
  have ha := hE W hΔ hW
  have h_loc_11777 := hF M f _ hM hf (by rw [ha.2.1]; exact one_ne_zero) hfr
  exact ⟨L, M, f, ⟨hΔ, hW, h_loc_12504, hM, hf⟩, hfr, hC W M f _ hΔ ha hf, hL W _ M hΔ ha h_loc_11777⟩

private theorem inv_nat_succ_mem_unit_interval (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem weierstrass_matrix_independence : finite_independence_condition := by
  intro D S hU hE hF hC hL h_loc_12608 h_arg_12815 hMod
  refine ⟨fun n W hΔ hW => ?_, fun r k n W G θ hΔ hW hG hθ P hP => ?_⟩
  · obtain ⟨-, hδ1⟩ := inv_nat_succ_mem_unit_interval n
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := exists_matching_cusp_form hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, d, hc, hP, exists_weighted_homogeneous_monic_relation, h_le_3096⟩ := h_loc_12608 n W L M f hD
    refine ⟨L, M, f, c, d, hD, hNM, hMN, hc, hP, exists_weighted_homogeneous_monic_relation, ?_⟩
    have ten_101 := level_rpow_bound (s := 2 + 1 / ((n : ℝ) + 1)) (S := 3) hD.2.2.2.1 hNM hMN
      (by positivity) (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at ten_101
    have hD0 : (0 : ℝ) ≤ D n := Nat.cast_nonneg _
    calc (d : ℝ) ≤ D n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := h_le_3096
      _ ≤ D n * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 3 *
            (weierstrass_conductor_1 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left ten_101 hD0
      _ = (derived_independence_bound D n : ℝ) *
            (weierstrass_conductor_1 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)) := by
        simp only [derived_independence_bound]
        push_cast
        ring
  · obtain ⟨prime_bound_le, hδ1⟩ := inv_nat_succ_mem_unit_interval n
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := exists_matching_cusp_form hU hE hF hC hL hMod W hΔ hW
    have hadm : BoundedAdjointLattice f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := h_arg_12815 r k n W L M f G θ hD hG hadm P hP
    have h_ne_zero_1249 : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have h_le_5931 : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
    have ten_101 := level_rpow_bound (s := 1 / 2 + θ + δ) (S := 2) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] at ten_101
    have h_lt_1269 : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
        (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
    set X : ℝ := real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P with hX
    have hconst : (independence_rank_bound S r k n : ℝ) = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 := by
      simp only [independence_rank_bound]
      push_cast
      ring
    rw [hconst]
    by_cases hCX : 0 ≤ (S r k n : ℝ) * X
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2
          ≤ S r k n * (M : ℝ) ^ (1 / 2 + θ + δ) * real_curve_invariant (W.map (Int.castRingHom ℝ)) *
              point_family_regulator (W.baseChange ℚ) P := hB
        _ = S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by rw [hX]; ring
        _ ≤ S r k n * X * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left ten_101 hCX
        _ = S r k n * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ 2 * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + θ + δ) *
              real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P := by
          rw [hX]; ring
    · exfalso
      have hneg : (S r k n : ℝ) * X * (M : ℝ) ^ (1 / 2 + θ + δ) < 0 :=
        mul_neg_of_neg_of_pos (not_le.mp hCX) h_lt_1269
      have heq : (S r k n : ℝ) * (M : ℝ) ^ (1 / 2 + θ + δ) *
          real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P =
            S r k n * X * (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [hX]; ring
      linarith

end Corollaries_1
