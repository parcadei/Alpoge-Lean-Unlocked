module
public import P.IterationBound_M55102

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem complex_curve_height_pos_of_discr_ne_zero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < complex_curve_height (W.map (Int.castRingHom ℂ)) := by
  by_contra h
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 :=
    (le_max_left _ _).trans (not_lt.mp h)
  have abv_100 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 :=
    (le_max_right _ _).trans (not_lt.mp h)
  have integer_ring_criterion_of_saturation : (W.map (Int.castRingHom ℂ)).c₄ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      (le_antisymm h4 (by positivity)))
  have valuation_extension_of_approximation : (W.map (Int.castRingHom ℂ)).c₆ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm abv_100 (by positivity)))
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [integer_ring_criterion_of_saturation, valuation_extension_of_approximation, WeierstrassCurve.map_Δ] at hrel
  have : ((W.Δ : ℤ) : ℂ) = 0 := by
    have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
    simpa [h1728] using hrel
  exact hΔ (by exact_mod_cast this)

private theorem log_twice_sq_le_rpow (δ : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_ne_209 : (0 : ℝ) ≤ 2 * M := by positivity
  have hle_124 : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have hle : log (2 * M) ≤ (2 * M : ℝ) ^ (δ / 4) / (δ / 4) :=
    log_le_rpow_div h_ne_209 (by positivity)
  calc log (2 * M) ^ 2 ≤ ((2 * M : ℝ) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hle_124 hle 2
    _ = 16 / δ ^ 2 * ((2 * M : ℝ) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
      have hsq : ((2 * M : ℝ) ^ (δ / 4)) ^ 2 = (2 * M : ℝ) ^ (δ / 2) := by
        rw [← rpow_mul_natCast h_ne_209]
        ring_nf
      rw [hsq, mul_rpow (by norm_num) (by positivity)]
      ring

private theorem log_two_mul_sq_le_half_power_bound (n M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hδ1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr hn1
  have h2 : (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have h_lt_382 : 16 / (1 / ((n : ℝ) + 1)) ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    field_simp
  calc log (2 * M) ^ 2
      ≤ 16 / (1 / ((n : ℝ) + 1)) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := log_twice_sq_le_rpow _ hδ M hM
    _ = 16 * ((n : ℝ) + 1) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by rw [h_lt_382]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by ring

private theorem period_height_comparison (hA : sharp_szpiro_condition_1) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : is_period_pair W L) (hS : 0 < complex_curve_height W) :
    0 < period_pair_height L ∧ (period_pair_height L)⁻¹ ≤ 2 * complex_curve_height W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  have hpos : 0 < complex_curve_height W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have hei_109 : 0 < (1 / 2) * (complex_curve_height W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have h_loc_876 : 0 < period_pair_height L := hei_109.trans_le h
  refine ⟨h_loc_876, ?_⟩
  rw [inv_le_comm₀ h_loc_876 (by positivity)]
  calc (2 * complex_curve_height W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (complex_curve_height W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ period_pair_height L := h

theorem weierstrass_measure_log_bound : curve_measure_bound_2 := by
  intro c P h_mem_2554 hCoeff h_arg_9889 h_loc_12608 h_arg_3572 h_loc_13026 n W L M f ⟨hΔ, stable_subspace_of_commuting_span, hL, hM, hf⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_arg_13908
  set a := (W.baseChange ℚ).LFunction
  have ha : weierstrass_coefficient_condition_1 W a := h_mem_2554 W hΔ stable_subspace_of_commuting_span
  obtain ⟨c', hc1, hcle, hper⟩ := h_arg_9889 W L M f a hΔ hL hM ha hf
  have harnack_imaginary_part : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_le_3096⟩ := h_loc_12608 M f a c' L hM hc1 harnack_imaginary_part hf hper
  refine ⟨c', D, hc1, hper, hD, ?_⟩
  set S := complex_curve_height (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := complex_curve_height_pos_of_discr_ne_zero W hΔ
  obtain ⟨h_loc_876, hinv⟩ := period_height_comparison h_loc_13026 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_lt_1269 : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c' := by positivity
  have nor_101 : (c' : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    calc (c' : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_two_mul_sq_le_half_power_bound n M hM) (sq_nonneg _)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 + δ / 2 := by
    rw [h_arg_13908]
    push_cast
    field_simp
    ring
  have hP : cusp_form_size f ≤ (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2) := by
    have h := h_arg_3572 (2 * n + 1) M f a hM hf (hCoeff W a ha)
    rwa [parabolic_lie_automorphism_exp_of_nilpotent_ad] at h
  have hP0 : 0 ≤ cusp_form_size f := by
    unfold cusp_form_size
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_lt_833 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add h_lt_1269]; ring_nf
  have h_le_8188 : (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * cusp_form_size f * (period_pair_height L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h_loc_876]
    exact h_le_3096
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ) *
      S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * cusp_form_size f * (period_pair_height L)⁻¹ := h_le_8188
    _ ≤ 4 * π ^ 2 * ((c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2)) * (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) * S ^ (1 / 6 : ℝ)) := by ring
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) := by rw [h_lt_833]
    _ ≤ 2560 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by
      unfold scaled_quadratic_mul_odd_eval
      push_cast
      ring

end Corollaries_1
