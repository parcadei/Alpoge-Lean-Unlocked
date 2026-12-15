module
public import P.GaloisApproximationBound_M15497

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem level_rpow_bound {M N : ℕ} {s S : ℝ} (hM : 1 ≤ M) (hNM : N ∣ M)
    (hMN : M ∣ 2 ^ 12 * 3 ^ 3 * N) (hs : 0 ≤ s) (hsS : s ≤ S) :
    (M : ℝ) ^ s ≤ ((2 : ℝ) ^ 12 * 3 ^ 3) ^ S * (N : ℝ) ^ s := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at hNM
    omega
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

theorem weierstrass_matrix_identity : weierstrass_polynomial_property_2 := by
  intro hU hE hF hC hL _ _ h_loc_12608 h_arg_12815 hMod
  refine ⟨fun δ hδ => ?_, fun r k δ hδ => ?_⟩
  · obtain ⟨C, hC'⟩ := h_loc_12608 δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ), fun W hΔ hW => ?_⟩
    obtain ⟨L, M, f, hD, -, hNM, hMN⟩ := exists_matching_cusp_form hU hE hF hC hL hMod W hΔ hW
    obtain ⟨c, D, hc, hP, exists_weighted_homogeneous_monic_relation, h_le_3096⟩ := hC' W L M f hD
    refine ⟨L, M, f, c, D, hD, hNM, hMN, hc, hP, exists_weighted_homogeneous_monic_relation, ?_⟩
    have ten_101 := level_rpow_bound (s := 2 + δ) hD.2.2.2.1 hNM hMN (by positivity) le_rfl
    have h_lt_1269 : 0 < (M : ℝ) ^ (2 + δ) := rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    have analytic_geometry : 0 ≤ C := by
      by_contra h
      have hneg : C * (M : ℝ) ^ (2 + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) h_lt_1269
      linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    calc (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ) := h_le_3096
      _ ≤ C * (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (weierstrass_conductor_1 W : ℝ) ^ (2 + δ)) :=
        mul_le_mul_of_nonneg_left ten_101 analytic_geometry
      _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (2 + δ) * (weierstrass_conductor_1 W : ℝ) ^ (2 + δ) := by ring
  · obtain ⟨C, hC'⟩ := h_arg_12815 r k δ hδ
    refine ⟨C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ), fun W G θ hΔ hW hG hθ P hP => ?_⟩
    obtain ⟨L, M, f, hD, hfr, hNM, hMN⟩ := exists_matching_cusp_form hU hE hF hC hL hMod W hΔ hW
    have hadm : BoundedAdjointLattice f G θ := hθ.elim (fun h => Or.inr ⟨h, hfr⟩) Or.inl
    have hB := hC' W L M f G θ hD hG hadm P hP
    have h_ne_zero_1249 : 0 ≤ θ := by
      rcases hθ with h | h
      · rw [h]; norm_num
      · rw [h.1]
    have h_le_5931 : θ ≤ 1 / 4 := by
      rcases hθ with h | h
      · rw [h]
      · rw [h.1]; norm_num
    have ten_101 := level_rpow_bound (s := 1 / 2 + θ + δ) (S := 3 / 4 + δ) hD.2.2.2.1 hNM hMN
      (by linarith) (by linarith)
    have h_lt_1269 : 0 < (M : ℝ) ^ (1 / 2 + θ + δ) :=
      rpow_pos_of_pos (Nat.cast_pos.mpr hD.2.2.2.1) _
    by_cases hCX : 0 ≤ C * (real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P)
    · calc ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2
          ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ) * real_curve_invariant (W.map (Int.castRingHom ℝ)) *
              point_family_regulator (W.baseChange ℚ) P := hB
        _ = C * (real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P) *
              (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
        _ ≤ C * (real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P) *
              (((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + θ + δ)) :=
          mul_le_mul_of_nonneg_left ten_101 hCX
        _ = C * ((2 : ℝ) ^ 12 * 3 ^ 3) ^ (3 / 4 + δ) * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + θ + δ) *
              real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P := by ring
    · exfalso
      have hQ : 0 ≤ ‖iteratedDeriv r G 1‖ / r.factorial *
          (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 := by positivity
      have hneg : C * (real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P) *
          (M : ℝ) ^ (1 / 2 + θ + δ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hCX) h_lt_1269
      have heq : C * (M : ℝ) ^ (1 / 2 + θ + δ) * real_curve_invariant (W.map (Int.castRingHom ℝ)) *
          point_family_regulator (W.baseChange ℚ) P = C * (real_curve_invariant (W.map (Int.castRingHom ℝ)) *
            point_family_regulator (W.baseChange ℚ) P) * (M : ℝ) ^ (1 / 2 + θ + δ) := by ring
      linarith

end Corollaries_1
