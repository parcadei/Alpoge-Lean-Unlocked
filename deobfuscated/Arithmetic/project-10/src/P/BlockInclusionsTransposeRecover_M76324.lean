module

public import P.LeRangeThetaBound_M28907

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteIntegration_1

theorem integral_block_angle_weight_1 (p : double_block_equiv) (a b : ℝ) :
    ∫ θ in a..b, block_angle_weight θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold block_angle_weight
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem integral_block_angle_weight_2 (p : double_block_equiv) : ∫ θ in (0 : ℝ)..2 * π, block_angle_weight θ p = 0 := by
  simp [integral_block_angle_weight_1]

theorem integral_block_angle_weight (p : double_block_equiv) : ∫ θ in (0 : ℝ)..π, block_angle_weight θ p = 2 * p 1 := by
  rw [integral_block_angle_weight_1]; simp; ring

theorem integral_block_angle_second_half (p : double_block_equiv) : ∫ θ in π..2 * π, block_angle_weight θ p = -(2 * p 1) := by
  rw [integral_block_angle_weight_1]; simp; ring

theorem block_angle_eq_shifted_sine (d : double_block_equiv) : ∃ φ : ℝ, ∀ θ, block_angle_weight θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sum_sq]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, block_angle_weight]
  linear_combination -sin θ * h1 + cos θ * h2

theorem integral_abs_block_angle (d : double_block_equiv) (a : ℝ) : ∫ θ in a..a + π, |block_angle_weight θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := block_angle_eq_shifted_sine d
  have hper : Function.Periodic (fun θ => |block_angle_weight θ d|) π := fun θ => by
    simp only [angle_weight_add_pi, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have h_loc_24305 : ∫ θ in φ..φ + π, |block_angle_weight θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [h_loc_24305, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem angle_weight_identity (p q : double_block_equiv) (a : ℝ) :
    ∫ θ in a..a + π, max (block_angle_weight θ p) (block_angle_weight θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (block_angle_weight θ p) (block_angle_weight θ q) = (block_angle_weight θ (p + q) + |block_angle_weight θ (p - q)|) / 2 := fun θ => by
    rw [block_angle_weight_add, block_angle_weight_sub]
    rcases le_total (block_angle_weight θ p) (block_angle_weight θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((continuous_block_parameter _).intervalIntegrable _ _)
    ((continuous_block_parameter _).abs.intervalIntegrable _ _), integral_abs_block_angle, integral_block_angle_weight_1, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem integral_max_block_angle_eq_twice_dist (p q : double_block_equiv) :
    ∫ θ in (0 : ℝ)..2 * π, max (block_angle_weight θ p) (block_angle_weight θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (block_angle_weight θ p) (block_angle_weight θ q) :=
    (continuous_block_parameter p).max (continuous_block_parameter q)
  have h1 := angle_weight_identity p q 0
  have h2 := angle_weight_identity p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem twice_support_integral_eq_sum {K : Set double_block_equiv} (hK : IsBounded K) (a : ℝ) :
    2 * witt_lift_binary_variable_weight K = (∫ θ in a..a + π, ultrametric_theta_torsion_criterion K θ) + ∫ θ in a + π..a + π + π, ultrametric_theta_torsion_criterion K θ := by
  have hc := continuous_of_bounded_set hK
  have h := (theta_torsion_periodic K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), witt_lift_binary_variable_weight, h, add_assoc,
    ← two_mul π]
  ring

theorem theta_weight_antipodal_bound {K : Set double_block_equiv} (hK : IsBounded K) :
    2 * witt_lift_binary_variable_weight K = ∫ θ in (0 : ℝ)..0 + π, (ultrametric_theta_torsion_criterion K θ + ultrametric_theta_torsion_criterion K (θ + π)) := by
  have hc := continuous_of_bounded_set hK
  rw [twice_support_integral_eq_sum hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (ultrametric_theta_torsion_criterion K) π]

theorem interval_integral_mono_on {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem interval_integral_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem interval_length_mul_le_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using interval_integral_mono_on hab continuous_const hf h

theorem support_integral_le_add_pi_mul {K K' : Set double_block_equiv} (hK : IsBounded K) (hK' : IsBounded K') (p : double_block_equiv) (δ : ℝ)
    (h : ∀ θ, ultrametric_theta_torsion_criterion K θ ≤ ultrametric_theta_torsion_criterion K' θ + block_angle_weight θ p + δ) : witt_lift_binary_variable_weight K ≤ witt_lift_binary_variable_weight K' + π * δ := by
  have hc := continuous_of_bounded_set hK'
  have hp := continuous_block_parameter p
  have hint := interval_integral_mono_on two_pi_pos.le (continuous_of_bounded_set hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), integral_block_angle_weight_2,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold witt_lift_binary_variable_weight
  linarith

theorem witt_lift_difference_le {A B C D : Set double_block_equiv} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, ultrametric_theta_torsion_criterion A θ - ultrametric_theta_torsion_criterion B θ ≤ ultrametric_theta_torsion_criterion C θ - ultrametric_theta_torsion_criterion D θ) : witt_lift_binary_variable_weight A - witt_lift_binary_variable_weight B ≤ witt_lift_binary_variable_weight C - witt_lift_binary_variable_weight D := by
  have hint := interval_integral_mono_on two_pi_pos.le ((continuous_of_bounded_set hA).fun_sub (continuous_of_bounded_set hB))
    ((continuous_of_bounded_set hC).fun_sub (continuous_of_bounded_set hD)) fun θ _ => h θ
  rw [integral_sub ((continuous_of_bounded_set hA).intervalIntegrable _ _) ((continuous_of_bounded_set hB).intervalIntegrable _ _),
    integral_sub ((continuous_of_bounded_set hC).intervalIntegrable _ _) ((continuous_of_bounded_set hD).intervalIntegrable _ _)] at hint
  unfold witt_lift_binary_variable_weight
  linarith

end Ari_102.FiniteConfigurations.FiniteIntegration_1
