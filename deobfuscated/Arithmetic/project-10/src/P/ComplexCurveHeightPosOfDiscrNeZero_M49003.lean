module
public import P.IntegralFourierSeries_M74964

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace weierstrass_analyticity_1

theorem log_sq_le_rpow_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → log (2 * x) ^ 2 ≤ K * x ^ ε := by
  refine ⟨2 ^ ε * (2 / ε) ^ 2, by positivity, fun x hx => ?_⟩
  have h_le_8449 : 0 < 2 * x := by linarith
  have exh_100 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div h_le_8449.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add h_le_8449, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ exh_100 h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp

theorem complex_curve_height_pos_of_discr_ne_zero {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < complex_curve_height (W.map (Int.castRingHom ℂ)) := by
  unfold complex_curve_height
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  by_contra h
  have h_loc_2751 : W.c₄ = 0 := by
    by_contra eva_108
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₄‖ := norm_pos_iff.mpr (by simpa using eva_108)
    exact h ((pow_pos h0 3).trans_le (le_max_left _ _))
  have h_ne_zero_575 : W.c₆ = 0 := by
    by_contra eva_108
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₆‖ := norm_pos_iff.mpr (by simpa using eva_108)
    exact h ((pow_pos h0 2).trans_le (le_max_right _ _))
  have hrel := W.c_relation
  rw [h_loc_2751, h_ne_zero_575] at hrel
  apply hΔ
  omega

theorem complex_height_le_integer_height (W : WeierstrassCurve ℤ) :
    complex_curve_height (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold complex_curve_height
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

end weierstrass_analyticity_1

open weierstrass_analyticity_1

theorem weierstrass_analyticity_holds : weierstrass_analyticity_1 := by
  intro hLE hCB h_arg_8957 hML h_loc_11879 h_loc_24806 h_arg_11218 h_le_6322 δ hδ
  obtain ⟨C₁, hC₁⟩ := hML
  obtain ⟨C₂, hC₂⟩ := h_loc_24806 (δ / 3) (by positivity)
  obtain ⟨C₃, h_loc_13037⟩ := h_le_6322 (2 * δ) (by positivity)
  obtain ⟨K, hK0, hK⟩ := log_sq_le_rpow_1 (ε := δ / 3) (by positivity)
  refine ⟨8 * π ^ 2 * (C₁ ^ 2 * K) * max C₂ 0 * max C₃ 1 ^ (1 / 6 : ℝ), ?_⟩
  rintro W L M f ⟨hΔ, stable_subspace_of_commuting_span, hper, hM, hcoeff⟩
  have hE := hLE W hΔ stable_subspace_of_commuting_span
  have hN := h_arg_8957 W M f _ hΔ hE hcoeff
  obtain ⟨c, hc1, h_loc_19548, h_loc_21733⟩ := hC₁ W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, h_le_3096⟩ := h_loc_11879 M f _ c L hM hc1 (by simp [hE.2.1]) hcoeff h_loc_21733
  refine ⟨c, D, hc1, h_loc_21733, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have first_period_eq : (0 : ℝ) < M := by linarith
  have hc : (c : ℝ) ^ 2 ≤ C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3) := by
    calc (c : ℝ) ^ 2 ≤ (C₁ * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_19548 2
      _ = C₁ ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (K * (M : ℝ) ^ (δ / 3)) := mul_le_mul_of_nonneg_left (hK _ hMr) (sq_nonneg _)
      _ = _ := by ring
  have hP : cusp_form_size f ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) :=
    (hC₂ M f _ hM hcoeff (hCB W _ hE)).trans (by gcongr; exact le_max_left _ _)
  set S := complex_curve_height (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < S := complex_curve_height_pos_of_discr_ne_zero hΔ
  have hNM : (weierstrass_conductor_1 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have h_le_7875 : S ≤ max C₃ 1 * (weierstrass_conductor_1 W : ℝ) ^ (6 + 2 * δ) :=
    (complex_height_le_integer_height W).trans ((h_loc_13037 W hΔ stable_subspace_of_commuting_span).trans (by gcongr; exact le_max_left _ _))
  have h_le_1860 : S ^ (1 / 6 : ℝ) ≤ max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    calc S ^ (1 / 6 : ℝ) ≤ (max C₃ 1 * (weierstrass_conductor_1 W : ℝ) ^ (6 + 2 * δ)) ^ (1 / 6 : ℝ) := by
          gcongr
      _ = max C₃ 1 ^ (1 / 6 : ℝ) * (weierstrass_conductor_1 W : ℝ) ^ (1 + δ / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ _ := by gcongr
  have hA := h_arg_11218 _ L hper
  have h_lt_1189 : 0 < S ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have h_lt_68 : 0 < S ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have h_ne_zero_1198 : 0 < period_pair_height L := by linarith
  have hA1 : 1 ≤ 2 * S ^ (1 / 6 : ℝ) * period_pair_height L := by
    have hinv : S ^ (1 / 6 : ℝ) * S ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * period_pair_height L ≤
      4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by
    have hY : 0 ≤ max C₂ 0 * (M : ℝ) ^ (1 + δ / 3) := by
      have := le_max_right C₂ 0
      positivity
    calc (D : ℝ) * period_pair_height L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * cusp_form_size f := h_le_3096
      _ ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have ten_101 : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add first_period_eq, ← Real.rpow_add first_period_eq]
    ring_nf
  calc (D : ℝ) ≤ D * (2 * S ^ (1 / 6 : ℝ) * period_pair_height L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * S ^ (1 / 6 : ℝ) * (D * period_pair_height L) := by ring
    _ ≤ 2 * (max C₃ 1 ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * (C₁ ^ 2 * K * (M : ℝ) ^ (δ / 3)) * (max C₂ 0 * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (by positivity) (by positivity)
    _ = _ := by
      rw [← ten_101]
      ring

end Corollaries_1
