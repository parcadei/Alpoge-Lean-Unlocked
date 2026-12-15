module
public import P.CombinedIterationBound_M18188

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem log_two_mul_sq_le_third_power_bound (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    log (2 * x) ^ 2 ≤ 72 * ((n : ℝ) + 1) ^ 2 * x ^ (1 / ((n : ℝ) + 1) / 3) := by
  set ε : ℝ := 1 / ((n : ℝ) + 1) / 3 with h_arg_3884
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε : 0 < ε := by positivity
  have congruent_one_pow : ε ≤ 1 := by
    rw [h_arg_3884, div_le_one (by norm_num), div_le_iff₀ hn]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h_le_8449 : 0 < 2 * x := by linarith
  have exh_100 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div h_le_8449.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add h_le_8449, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  have h_loc_15680 : (2 : ℝ) ^ ε ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) congruent_one_pow
  have hinv : 2 / ε = 6 * ((n : ℝ) + 1) := by
    rw [h_arg_3884]
    field_simp
    ring
  have h_le_1241 : 0 ≤ x ^ ε := by positivity
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ exh_100 h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp
    _ ≤ 2 * (2 / ε) ^ 2 * x ^ ε := by
      apply mul_le_mul_of_nonneg_right _ h_le_1241
      exact mul_le_mul_of_nonneg_right h_loc_15680 (sq_nonneg _)
    _ = 72 * ((n : ℝ) + 1) ^ 2 * x ^ ε := by
      rw [hinv]
      ring

private theorem sixth_root_le_self_add_one {x : ℝ} (hx : 0 ≤ x) : x ^ (1 / 6 : ℝ) ≤ x + 1 := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith

private theorem complex_curve_height_pos {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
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

private theorem complex_curve_height_le_max_invariants (W : WeierstrassCurve ℤ) :
    complex_curve_height (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold complex_curve_height
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

theorem computable_real_height_bound : computable_real_condition := by
  intro c P S hLE hCB h_arg_8957 hML h_loc_11879 h_loc_24806 h_arg_11218 h_le_6322 n W L M f ⟨hΔ, stable_subspace_of_commuting_span, hper, hM, hcoeff⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_arg_13908
  have prime_bound_le : 0 < δ := by positivity
  have hE := hLE W hΔ stable_subspace_of_commuting_span
  have hN := h_arg_8957 W M f _ hΔ hE hcoeff
  obtain ⟨k, val_151, det_ne_zero_1, ultrafilter_prime_weight⟩ := hML W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, h_le_3096⟩ := h_loc_11879 M f _ k L hM val_151 (by simp [hE.2.1]) hcoeff ultrafilter_prime_weight
  refine ⟨k, D, val_151, ultrafilter_prime_weight, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have first_period_eq : (0 : ℝ) < M := by linarith
  have hk : (k : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3)) := by
    calc (k : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) det_ne_zero_1 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_two_mul_sq_le_third_power_bound n hMr) (sq_nonneg _)
  have he : (1 : ℝ) / (((3 * n + 2 : ℕ) : ℝ) + 1) = δ / 3 := by
    rw [h_arg_13908]
    push_cast
    field_simp
    ring
  have hPf : cusp_form_size f ≤ (P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    have h := h_loc_24806 (3 * n + 2) M f _ hM hcoeff (hCB W _ hE)
    rwa [he] at h
  set sz := complex_curve_height (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < sz := complex_curve_height_pos hΔ
  have hNM : (weierstrass_conductor_1 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have h_le_7875 : sz ≤ (S n : ℝ) * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ) :=
    (complex_curve_height_le_max_invariants W).trans (h_le_6322 n W hΔ stable_subspace_of_commuting_span)
  have h_le_1860 : sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
    calc sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) * (weierstrass_conductor_1 W : ℝ) ^ (6 + δ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow hS0.le h_le_7875 (by norm_num)
      _ = (S n : ℝ) ^ (1 / 6 : ℝ) * (weierstrass_conductor_1 W : ℝ) ^ (1 + δ / 6) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
        apply mul_le_mul (sixth_root_le_self_add_one (by positivity)) _ (by positivity)
          (by positivity)
        calc (weierstrass_conductor_1 W : ℝ) ^ (1 + δ / 6) ≤ (M : ℝ) ^ (1 + δ / 6) :=
              Real.rpow_le_rpow (by positivity) hNM (by positivity)
          _ ≤ (M : ℝ) ^ (1 + δ / 3) := Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  have hA := h_arg_11218 _ L hper
  have h_lt_1189 : 0 < sz ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have h_lt_68 : 0 < sz ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have h_ne_zero_1198 : 0 < period_pair_height L := by linarith
  have hA1 : 1 ≤ 2 * sz ^ (1 / 6 : ℝ) * period_pair_height L := by
    have hinv : sz ^ (1 / 6 : ℝ) * sz ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * period_pair_height L ≤
      4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
        ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by
    calc (D : ℝ) * period_pair_height L ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * cusp_form_size f := h_le_3096
      _ ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have ten_101 : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add first_period_eq, ← Real.rpow_add first_period_eq]
    ring_nf
  have hpi : 8 * π ^ 2 ≤ 80 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have h_mem_588 : 0 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
      ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ) := by positivity
  calc (D : ℝ) ≤ D * (2 * sz ^ (1 / 6 : ℝ) * period_pair_height L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * sz ^ (1 / 6 : ℝ) * (D * period_pair_height L) := by ring
    _ ≤ 2 * (((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
            ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_1198.le) (by positivity)
    _ = 8 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := by
      rw [← ten_101]
      ring
    _ ≤ 80 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := mul_le_mul_of_nonneg_right hpi h_mem_588
    _ = (combined_iteration_bound c P S n : ℝ) * (M : ℝ) ^ (2 + δ) := by
      simp only [combined_iteration_bound]
      push_cast
      ring

end Corollaries_1
