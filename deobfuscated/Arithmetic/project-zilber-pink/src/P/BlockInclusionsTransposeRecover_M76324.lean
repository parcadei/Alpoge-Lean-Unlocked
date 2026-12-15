module

public import P.LeRangeThetaBound_M28907

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteIntegration_1

private theorem block_inclusions_transpose_recover {K : Set double_block_equiv} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (ultrametric_theta_torsion_criterion K) MeasureTheory.volume a b :=
  (continuous_of_bounded_set hK).intervalIntegrable a b

theorem interval_integral_mono_on {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) :
    ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem interval_integral_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr (Set.uIcc_of_le hab ▸ h)

theorem interval_length_mul_le_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using interval_integral_mono_on hab continuous_const hf h

theorem integral_block_angle_weight_1 (p : double_block_equiv) (a b : ℝ) :
    ∫ θ in a..b, block_angle_weight θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  simp only [block_angle_weight]
  rw [integral_add (intervalIntegrable_cos.const_mul _) (intervalIntegrable_sin.const_mul _)]
  simp only [integral_const_mul, integral_cos, integral_sin]

theorem integral_block_angle_weight_2 (p : double_block_equiv) : ∫ θ in (0 : ℝ)..2 * π, block_angle_weight θ p = 0 := by
  simp [integral_block_angle_weight_1]

theorem integral_block_angle_weight (p : double_block_equiv) : ∫ θ in (0 : ℝ)..π, block_angle_weight θ p = 2 * p 1 := by
  rw [integral_block_angle_weight_1]; norm_num; ring

theorem integral_block_angle_second_half (p : double_block_equiv) : ∫ θ in π..2 * π, block_angle_weight θ p = -(2 * p 1) := by
  rw [integral_block_angle_weight_1]; norm_num; ring

theorem block_angle_eq_shifted_sine (d : double_block_equiv) : ∃ φ : ℝ, ∀ θ, block_angle_weight θ d = ‖d‖ * sin (θ - φ) := by
  have hz : ‖(⟨d 1, -d 0⟩ : ℂ)‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sum_sq]; ring_nf
  refine ⟨Complex.arg ⟨d 1, -d 0⟩, fun θ => ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨d 1, -d 0⟩
  have h2 := Complex.norm_mul_sin_arg ⟨d 1, -d 0⟩
  rw [hz] at h1 h2
  rw [sin_sub, block_angle_weight]
  linear_combination -(sin θ) * h1 + cos θ * h2

theorem integral_abs_block_angle (d : double_block_equiv) (a : ℝ) : ∫ θ in a..a + π, |block_angle_weight θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := block_angle_eq_shifted_sine d
  have hper : Function.Periodic (fun θ => |block_angle_weight θ d|) π := fun θ => by simp [angle_weight_add_pi]
  rw [hper.intervalIntegral_add_eq a φ, interval_integral_congr (le_add_of_nonneg_right pi_pos.le)
    (g := fun θ => ‖d‖ * sin (θ - φ)) fun θ hθ => by
      rw [hφ, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])))],
    integral_const_mul, integral_comp_sub_right sin]
  simp [integral_sin]; ring

theorem angle_weight_identity (p q : double_block_equiv) (a : ℝ) :
    ∫ θ in a..a + π, max (block_angle_weight θ p) (block_angle_weight θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have h : ∀ θ, max (block_angle_weight θ p) (block_angle_weight θ q) =
      (block_angle_weight θ (p + q) + |block_angle_weight θ (p - q)|) / 2 := fun θ => by
    rw [block_angle_weight_add, block_angle_weight_sub]; grind
  simp only [h]
  rw [integral_div, integral_add ((continuous_block_parameter _).intervalIntegrable _ _)
    ((continuous_block_parameter _).abs.intervalIntegrable _ _), integral_block_angle_weight_1, integral_abs_block_angle,
    dist_eq_norm]
  simp [sin_add_pi, cos_add_pi]; ring

theorem integral_max_block_angle_eq_twice_dist (p q : double_block_equiv) :
    ∫ θ in (0 : ℝ)..2 * π, max (block_angle_weight θ p) (block_angle_weight θ q) = 2 * dist p q := by
  have hc := ((continuous_block_parameter p).max (continuous_block_parameter q)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have h0 := angle_weight_identity p q 0
  have h1 := angle_weight_identity p q π
  rw [zero_add] at h0
  rw [← two_mul] at h1
  rw [← integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h0, h1]
  simp; ring

theorem twice_support_integral_eq_sum {K : Set double_block_equiv} (hK : IsBounded K) (a : ℝ) :
    2 * witt_lift_binary_variable_weight K = (∫ θ in a..a + π, ultrametric_theta_torsion_criterion K θ) + ∫ θ in a + π..a + π + π, ultrametric_theta_torsion_criterion K θ := by
  rw [integral_add_adjacent_intervals (block_inclusions_transpose_recover hK _ _) (block_inclusions_transpose_recover hK _ _),
    add_assoc, ← two_mul, ← (theta_torsion_periodic K).intervalIntegral_add_eq 0 a, zero_add, witt_lift_binary_variable_weight]
  ring

theorem theta_weight_antipodal_bound {K : Set double_block_equiv} (hK : IsBounded K) :
    2 * witt_lift_binary_variable_weight K = ∫ θ in (0 : ℝ)..0 + π, (ultrametric_theta_torsion_criterion K θ + ultrametric_theta_torsion_criterion K (θ + π)) := by
  have hc := continuous_of_bounded_set hK
  rw [integral_add (g := fun θ => ultrametric_theta_torsion_criterion K (θ + π)) (block_inclusions_transpose_recover hK _ _)
    ((hc.comp (continuous_add_const π)).intervalIntegrable _ _),
    integral_comp_add_right (ultrametric_theta_torsion_criterion K), twice_support_integral_eq_sum hK 0]

theorem support_integral_le_add_pi_mul {K K' : Set double_block_equiv} (hK : IsBounded K) (hK' : IsBounded K') (p : double_block_equiv)
    (δ : ℝ) (h : ∀ θ, ultrametric_theta_torsion_criterion K θ ≤ ultrametric_theta_torsion_criterion K' θ + block_angle_weight θ p + δ) : witt_lift_binary_variable_weight K ≤ witt_lift_binary_variable_weight K' + π * δ := by
  have hd := (continuous_block_parameter p).intervalIntegrable (μ := MeasureTheory.volume)
  have := interval_integral_mono_on (a := 0) (b := 2 * π) (by positivity) (continuous_of_bounded_set hK)
    (((continuous_of_bounded_set hK').add (continuous_block_parameter p)).add continuous_const) fun θ _ => h θ
  simp only [Pi.add_apply] at this
  rw [integral_add ((block_inclusions_transpose_recover hK' _ _).add (hd _ _)) intervalIntegrable_const,
    integral_add (block_inclusions_transpose_recover hK' _ _) (hd _ _), integral_block_angle_weight_2, integral_const] at this
  simp only [witt_lift_binary_variable_weight, smul_eq_mul] at this ⊢
  linarith

theorem witt_lift_difference_le {A B C D : Set double_block_equiv} (hA : IsBounded A) (hB : IsBounded B)
    (hC : IsBounded C) (hD : IsBounded D) (h : ∀ θ, ultrametric_theta_torsion_criterion A θ - ultrametric_theta_torsion_criterion B θ ≤ ultrametric_theta_torsion_criterion C θ - ultrametric_theta_torsion_criterion D θ) :
    witt_lift_binary_variable_weight A - witt_lift_binary_variable_weight B ≤ witt_lift_binary_variable_weight C - witt_lift_binary_variable_weight D := by
  have := interval_integral_mono_on (a := 0) (b := 2 * π) (by positivity)
    ((continuous_of_bounded_set hA).sub (continuous_of_bounded_set hB)) ((continuous_of_bounded_set hC).sub (continuous_of_bounded_set hD))
    fun θ _ => h θ
  simp only [Pi.sub_apply] at this
  rw [integral_sub (block_inclusions_transpose_recover hA _ _) (block_inclusions_transpose_recover hB _ _), integral_sub (block_inclusions_transpose_recover hC _ _) (block_inclusions_transpose_recover hD _ _)] at this
  simp only [witt_lift_binary_variable_weight]
  linarith

end Ari_102.FiniteConfigurations.FiniteIntegration_1
