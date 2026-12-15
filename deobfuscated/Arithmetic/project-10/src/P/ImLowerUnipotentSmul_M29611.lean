module
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace meromorphic_weierstrass_condition
open Metric in
theorem norm_le_div_pow_of_mul_bound {G : ℂ → ℂ} {r S : ℝ} {e : ℕ} (hr : 0 < r) (hG : AnalyticOnNhd ℂ G (closedBall 0 r))
    (hS : ∀ q : ℂ, ‖q‖ ≤ r → ‖q ^ e * G q‖ ≤ S) {w : ℂ} (hw : ‖w‖ ≤ r) : ‖G w‖ ≤ S / r ^ e := by
  have hd : DiffContOnCl ℂ G (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hr.ne']
    exact hG.differentiableOn
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun z hz => ?_) ?_
  · rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hz
    have := hS z hz.le
    rw [norm_mul, norm_pow, hz] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [closure_ball 0 hr.ne']
    simpa using hw

open Metric in
theorem log_norm_zero_le_circle_average {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hG : AnalyticOnNhd ℂ G (closedBall 0 r))
    (h0 : G 0 ≠ 0) : Real.log ‖G 0‖ ≤ circleAverage (fun z => Real.log ‖G z‖) 0 r := by
  have hG' : AnalyticOnNhd ℂ G (closedBall 0 |r|) := by rwa [abs_of_pos hr]
  rw [hG'.circleAverage_log_norm hr.ne' h0, le_add_iff_nonneg_left]
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall (0 : ℂ) |r|
  · apply mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG' u)
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · apply Real.log_nonneg
      rw [mem_closedBall_zero_iff, abs_of_pos hr] at hu
      rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
      exact hu
  · simp [hu]

theorem circle_map_eq_q_param (Y θ : ℝ) :
    circleMap 0 (exp (-2 * π * Y)) θ =
      Function.Periodic.qParam 1 (((θ / (2 * π) : ℝ) : ℂ) + Y * Complex.I) := by
  rw [circleMap, Function.Periodic.qParam, zero_add, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem im_lower_unipotent_smul (M : ℕ) (τ : ℍ) :
    (modular_matrix_2 M • τ).im = τ.im / ((M * τ.re + 1) ^ 2 + (M * τ.im) ^ 2) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp [modular_matrix_2, Complex.normSq_apply]
  ring

theorem q_param_bound_of_closed_ball_bound {M e : ℕ} {Y S K : ℝ} {G : ℂ → ℂ} (hM : 1 ≤ M) (hY : 0 < Y)
    (h_le_1457 : Y ≤ 1 / (4 * (M : ℝ) ^ 2)) (hK : 1 ≤ K) (h_lt_1189 : 0 < S)
    (hmax : ∀ w : ℂ, ‖w‖ ≤ exp (-2 * π * Y) → ‖G w‖ ≤ S / exp (-2 * π * Y) ^ e)
    {τ : ℍ} (hτ : τ.im = Y) (h_exists_154 : |M * τ.re + 1| ≤ M * Y)
    (hdom : ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (modular_matrix_2 M • τ : ℍ))‖)
    (eva_108 : G (Function.Periodic.qParam 1 τ) ≠ 0) :
    Real.log ‖G (Function.Periodic.qParam 1 τ)‖ ≤
      Real.log K + Real.log S + 4 * π * e * Y - π * e / ((M : ℝ) ^ 2 * Y) := by
  set r := exp (-2 * π * Y) with hr
  set q := Function.Periodic.qParam 1 (τ : ℂ)
  set q' := Function.Periodic.qParam 1 ((modular_matrix_2 M • τ : ℍ) : ℂ)
  have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hq : ‖q‖ = r := by simp [q, Function.Periodic.norm_qParam, hτ, hr]
  have hden : (M * τ.re + 1) ^ 2 + (M * τ.im) ^ 2 ≤ 2 * (M : ℝ) ^ 2 * Y ^ 2 := by
    have := sq_le_sq' (abs_le.1 h_exists_154).1 (abs_le.1 h_exists_154).2
    rw [hτ]; nlinarith
  have h_loc_9470 : 0 < (M * τ.re + 1) ^ 2 + (M * τ.im) ^ 2 := by rw [hτ]; positivity
  have has_fderiv_at_im_of_has_deriv_at : π / ((M : ℝ) ^ 2 * Y) ≤ 2 * π * (modular_matrix_2 M • τ).im := by
    rw [im_lower_unipotent_smul, hτ, div_le_iff₀ (by positivity)]
    rw [hτ] at hden h_loc_9470
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ h_loc_9470]
    have := pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ π)]
  have h_le_5184 : ‖q'‖ ≤ exp (-π / ((M : ℝ) ^ 2 * Y)) := by
    simp only [q', Function.Periodic.norm_qParam, div_one, coe_im]
    apply exp_le_exp.2
    rw [neg_div]
    linarith
  have hρr : exp (-π / ((M : ℝ) ^ 2 * Y)) ≤ r := by
    rw [hr]
    apply exp_le_exp.2
    have h4 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at h_le_1457; linarith
    have h5 : 2 * π * Y ≤ π / ((M : ℝ) ^ 2 * Y) := by
      rw [le_div_iff₀ (by positivity)]
      have := pi_pos
      have h_le_6454 : Y ≤ 1 := by nlinarith
      have abv_100 : 2 * (M : ℝ) ^ 2 * Y * Y ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_left h_le_6454 (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2 * Y)]
      nlinarith [mul_le_mul_of_nonneg_left abv_100 (by positivity : (0 : ℝ) ≤ π)]
    rw [neg_div]
    linarith
  have h_le_4407 : ‖G q'‖ ≤ S / r ^ e := hmax q' (h_le_5184.trans hρr)
  have h_loc_24420 : 0 < r := exp_pos _
  have h_lt_377 : 0 < ‖G q‖ := norm_pos_iff.2 eva_108
  have key : ‖G q‖ ≤ K * (exp (-π / ((M : ℝ) ^ 2 * Y)) ^ e * S / r ^ e) / r ^ e := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hq] at hdom
    have h1 : ‖q'‖ ^ e * ‖G q'‖ ≤ exp (-π / ((M : ℝ) ^ 2 * Y)) ^ e * (S / r ^ e) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_le_5184 e) h_le_4407 (norm_nonneg _) (by positivity)
    have h2 := (hdom.trans (mul_le_mul_of_nonneg_left h1 (by linarith)))
    rw [le_div_iff₀ (pow_pos h_loc_24420 e)]
    calc ‖G q‖ * r ^ e = r ^ e * ‖G q‖ := mul_comm _ _
      _ ≤ _ := h2
      _ = _ := by ring
  have exh_100 := Real.log_le_log h_lt_377 key
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp, hr, Real.log_exp] at exh_100
  have : (e : ℝ) * (-π / ((M : ℝ) ^ 2 * Y)) = -(π * e / ((M : ℝ) ^ 2 * Y)) := by ring
  linarith

end meromorphic_weierstrass_condition

theorem meromorphic_weierstrass_condition_holds : meromorphic_weierstrass_condition := by
  intro M e Y S K G hM hY h_le_1457 hK hG hne_106 hS hdom
  set r := exp (-2 * π * Y) with hr
  have h_loc_24420 : 0 < r := exp_pos _
  have hmax : ∀ w : ℂ, ‖w‖ ≤ r → ‖G w‖ ≤ S / r ^ e := fun w hw => meromorphic_weierstrass_condition.norm_le_div_pow_of_mul_bound h_loc_24420 hG hS hw
  have h_lt_1189 : 0 < S := by
    have h := hne_106.trans (hmax 0 (by simp [h_loc_24420.le]))
    rw [le_div_iff₀ (pow_pos h_loc_24420 e), one_mul] at h
    exact lt_of_lt_of_le (pow_pos h_loc_24420 e) h
  have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast hM
  have h_ne_zero_109 : G 0 ≠ 0 := norm_pos_iff.1 (by linarith)
  set h_loc_9463 := Real.log K + Real.log S + 4 * π * e * Y - π * e / ((M : ℝ) ^ 2 * Y) with h_arg_7825
  set h_loc_20808 := Real.log S + 2 * π * e * Y with h_mem_1976
  set φ : ℝ → ℝ := fun θ => Real.log ‖G (circleMap 0 r θ)‖ with hφ
  have hper : Function.Periodic φ (2 * π) := fun θ => by simp only [φ, periodic_circleMap 0 r θ]
  have h_loc_20819 : Metric.sphere (0 : ℂ) |r| ⊆ Metric.closedBall 0 r := by
    rw [abs_of_pos h_loc_24420]; exact Metric.sphere_subset_closedBall
  have h_integrable_74 : IntervalIntegrable φ MeasureTheory.volume 0 (2 * π) :=
    MeromorphicOn.circleIntegrable_log_norm (hG.mono h_loc_20819).meromorphicOn
  have hint : ∀ a b, IntervalIntegrable φ MeasureTheory.volume a b :=
    hper.intervalIntegrable₀ two_pi_pos.ne' h_integrable_74
  have hae : ∀ᵐ θ, G (circleMap 0 r θ) ≠ 0 := by
    have h1 : G ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (Metric.closedBall (0 : ℂ) r) :=
      hG.preimage_zero_mem_codiscreteWithin h_ne_zero_109 (by simp [h_loc_24420.le]) (Metric.isConnected_closedBall h_loc_24420.le)
    have h3 := circleMap_preimage_codiscrete h_loc_24420.ne' (Filter.codiscreteWithin_mono h_loc_20819 h1)
    have h4 := ae_restrict_le_codiscreteWithin (μ := MeasureTheory.volume)
      MeasurableSet.univ h3
    rw [MeasureTheory.Measure.restrict_univ] at h4
    exact h4

  set a := 2 * π * (-1 / (M : ℝ) - Y) with ha
  have h_lt_904 : 4 * π * Y ≤ 2 * π := by
    have h4 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at h_le_1457; linarith
    have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
    have h_loc_16465 : 4 * Y ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ 4 * Y)]
    nlinarith [pi_pos, mul_le_mul_of_nonneg_left h_loc_16465 pi_pos.le]
  have h_loc_3284 : circleAverage (fun z => Real.log ‖G z‖) 0 r =
      (2 * π)⁻¹ * ((∫ θ in a..a + 4 * π * Y, φ θ) + ∫ θ in a + 4 * π * Y..a + 2 * π, φ θ) := by
    rw [circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    congr 1
    have := hper.intervalIntegral_add_eq 0 a
    rw [zero_add] at this
    exact this
  have h_le_2106 : (∫ θ in a..a + 4 * π * Y, φ θ) ≤ 4 * π * Y * h_loc_9463 := by
    have h := intervalIntegral.integral_mono_ae_restrict (by have := pi_pos; nlinarith : a ≤ a + 4 * π * Y)
      (hint _ _) (intervalIntegrable_const (c := h_loc_9463)) ?_
    · simpa [intervalIntegral.integral_const] using h
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
      MeasureTheory.ae_restrict_of_ae hae] with θ hθ eva_108
    have tan_101 := meromorphic_weierstrass_condition.circle_map_eq_q_param Y θ
    set x := θ / (2 * π) with hx
    have h_lt_195 : 0 < ((x : ℂ) + Y * Complex.I).im := by simp [hY]
    set τ : ℍ := ⟨_, h_lt_195⟩
    have hq : circleMap 0 r θ = Function.Periodic.qParam 1 (τ : ℂ) := tan_101
    have twisted_real_part_cosine_bound : τ.re = x := by simp [τ, UpperHalfPlane.re]
    have has_fderiv_at_im_of_has_deriv_at : τ.im = Y := by simp [τ, UpperHalfPlane.im]
    have hx1 : -1 / (M : ℝ) - Y ≤ x := by
      rw [hx, le_div_iff₀ two_pi_pos]; linarith [hθ.1]
    have hx2 : x ≤ -1 / (M : ℝ) + Y := by
      rw [hx, div_le_iff₀ two_pi_pos]; linarith [hθ.2]
    have h_loc_5568 : (M : ℝ) * (-1 / (M : ℝ)) = -1 := by field_simp
    have h_exists_154 : |(M : ℝ) * τ.re + 1| ≤ M * Y := by
      rw [twisted_real_part_cosine_bound, abs_le]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hx1 h_lt_1269.le]
      · nlinarith [mul_le_mul_of_nonneg_left hx2 h_lt_1269.le]
    have := meromorphic_weierstrass_condition.q_param_bound_of_closed_ball_bound hM hY h_le_1457 hK h_lt_1189 hmax has_fderiv_at_im_of_has_deriv_at h_exists_154 (hdom τ has_fderiv_at_im_of_has_deriv_at h_exists_154) (hq ▸ eva_108)
    simp only [φ]
    rw [hq]
    exact this
  have h_le_6618 : (∫ θ in a + 4 * π * Y..a + 2 * π, φ θ) ≤ (2 * π - 4 * π * Y) * h_loc_20808 := by
    have h := intervalIntegral.integral_mono_ae_restrict (by linarith : a + 4 * π * Y ≤ a + 2 * π)
      (hint _ _) (intervalIntegrable_const (c := h_loc_20808)) ?_
    · simpa [intervalIntegral.integral_const, show a + 2 * π - (a + 4 * π * Y) = 2 * π - 4 * π * Y by
        ring] using h
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae] with θ eva_108
    have hn : ‖circleMap 0 r θ‖ ≤ r := by simp [abs_of_pos h_loc_24420]
    have h1 := Real.log_le_log (norm_pos_iff.2 eva_108) (hmax _ hn)
    rw [Real.log_div h_lt_1189.ne' (pow_pos h_loc_24420 e).ne', Real.log_pow, hr, Real.log_exp] at h1
    simp only [φ, h_loc_20808]
    linarith
  have blo_104 := (Real.log_nonneg hne_106).trans (meromorphic_weierstrass_condition.log_norm_zero_le_circle_average h_loc_24420 hG h_ne_zero_109)
  rw [h_loc_3284] at blo_104
  have hsum : 0 ≤ 2 * Y * h_loc_9463 + (1 - 2 * Y) * h_loc_20808 := by
    have h2 : (2 * π)⁻¹ * (4 * π * Y * h_loc_9463 + (2 * π - 4 * π * Y) * h_loc_20808) =
        2 * Y * h_loc_9463 + (1 - 2 * Y) * h_loc_20808 := by
      field_simp
      ring
    rw [← h2]
    refine blo_104.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  have h1 : Y * (π * e / ((M : ℝ) ^ 2 * Y)) = π * e / (M : ℝ) ^ 2 := by field_simp
  simp only [h_loc_9463, h_loc_20808] at hsum
  linear_combination hsum - 2 * h1


end Corollaries_1
