module

public import P.IntegralZeroSetBounds_M47483
public import P.ResidueWeightEqSucc_M71103

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace Ari_102.PrimeLocalAnalysis.AverageEstimates
open MetricCone

variable {L : Type*} [CompleteValuedLattice L] {x z : Mri_100 L} {R ϑ : ℝ} {r : ℕ}

theorem zero_mem_filtration_zero (hR : 0 ≤ R) : filtration_level_condition (0 : Mri_100 L) R :=
  ⟨by rw [Mri_100.zero_step]; exact ite_eq_left (by linarith),
    fun a ha => by rw [Mri_100.zero_step]; exact ite_eq_right (not_le.2 (by linarith))⟩

theorem height_le_of_filtration (hL : paired_integrals_eq_diagonal L = 1) (hR : 0 ≤ R) (hx : filtration_level_condition x R) : isi_100 x ≤ R := by
  have h := Mri_100.filtration_square_le hx.1 hx.2
  rw [hL, mul_one] at h
  nlinarith [matrix_norm_nonneg x]

theorem integral_bound_le_one (hL : paired_integrals_eq_diagonal L = 1) (S : L) : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S) ≤ 1 := by
  nlinarith [Mri_100.sq_eq_val S, CompleteValuedLattice.val_le_total S, matrix_norm_nonneg (Mri_100.algebraic_independent_of_adjoin_eq_top S)]

theorem abs_bilinear_form_le (hL : paired_integrals_eq_diagonal L = 1) (S : L) (x : Mri_100 L) : |matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) x| ≤ isi_100 x :=
  (abs_bilinear_form_le_1 _ _).trans (mul_le_of_le_one_left (matrix_norm_nonneg x) (integral_bound_le_one hL S))

theorem abs_projection_le_of_bounded (hL : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) : |x.mul_volume_ball_le_lintegral_of_circle_average| ≤ isi_100 x := by
  have h := abs_bilinear_form_le hL ⊤ x
  rwa [Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul] at h

theorem residual_linear_form_bound (theta_pos_1 : 0 < ϑ) (hz : scale_radius_condition z ϑ (r * ϑ)) (u : Mri_100 L) :
    matrix_family_bilinear_form z u = -(r * ϑ) * u.mul_volume_ball_le_lintegral_of_circle_average
      + ϑ * ∑ v : Fin (2 * r), matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  obtain ⟨hm, h₁, h₂⟩ := hz
  rw [Mri_100.pairing_eq_integral_add_boundary (by positivity) h₁ h₂ u]
  congr 1
  have local_sq_error_cutoff_estimate (k : ℕ) : ∫ a in ((k : ℝ) - r) * ϑ..((k : ℝ) + 1 - r) * ϑ, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a)) u
      = ϑ * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((k : ℝ) + 1 - r) * ϑ))) u := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun _ => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [Set.uIoc_of_le (by linarith)] at ha
    have hc : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ theta_pos_1, div_le_iff₀ theta_pos_1]
      push_cast
      constructor <;> linarith [ha.1, ha.2]
    rw [hm a, hc]
    push_cast
    ring_nf
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) (n := 2 * r) (f := fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a)) u)
    fun k _ => Mri_100.interval_integrable_step_pairing z u _ _
  push_cast at hs
  rw [show (0 - (r : ℝ)) * ϑ = -(r * ϑ) by ring, show (2 * (r : ℝ) - r) * ϑ = r * ϑ by ring] at hs
  rw [← hs, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => ϑ * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((k : ℝ) + 1 - r) * ϑ))) u)]
  exact Finset.sum_congr rfl fun k _ => local_sq_error_cutoff_estimate k

theorem scale_radius_modular_transition (theta_pos_1 : 0 < ϑ) (hz : filtration_level_condition z R) (hr : R ≤ r * ϑ) :
    scale_radius_condition (z.modular_transition ϑ 0 theta_pos_1) ϑ (r * ϑ) := by
  simp only [scale_radius_condition, filtration_level_condition, Mri_100.rounded_filtration_step, sub_zero, zero_add]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [mul_div_assoc, show ϑ * (⌈a / ϑ⌉ / ϑ) = (⌈a / ϑ⌉ : ℝ) by field_simp, Int.ceil_intCast]
  · rw [show -(r * ϑ) / ϑ = ((-(r : ℤ) : ℤ) : ℝ) by push_cast; field_simp, Int.ceil_intCast]
    exact top_unique (hz.1 ▸ z.anti (by push_cast; linarith))
  · exact hz.2 _ (by linarith [(div_le_iff₀' theta_pos_1).1 (Int.le_ceil (a / ϑ))])

end Ari_102.PrimeLocalAnalysis.AverageEstimates
