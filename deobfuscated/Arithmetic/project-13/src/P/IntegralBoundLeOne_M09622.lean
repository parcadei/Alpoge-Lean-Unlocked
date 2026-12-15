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
  ⟨Mri_100.const_step_eq_top (neg_nonpos.2 hR), fun _ ha => Mri_100.const_step_eq_bot_of_lt (hR.trans_lt ha)⟩

theorem height_le_of_filtration (hL : paired_integrals_eq_diagonal L = 1) (hR : 0 ≤ R) (hx : filtration_level_condition x R) : isi_100 x ≤ R := by
  have := Mri_100.filtration_square_le hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem integral_bound_le_one (hL : paired_integrals_eq_diagonal L = 1) (S : L) : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S) ≤ 1 := by
  have := Mri_100.val_le_total S
  rw [hL, ← Mri_100.sq_eq_val, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem abs_bilinear_form_le (hL : paired_integrals_eq_diagonal L = 1) (S : L) (x : Mri_100 L) : |matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) x| ≤ isi_100 x :=
  (abs_bilinear_form_le_1 _ _).trans (mul_le_of_le_one_left (matrix_norm_nonneg x) (integral_bound_le_one hL S))

theorem abs_projection_le_of_bounded (hL : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) : |x.mul_volume_ball_le_lintegral_of_circle_average| ≤ isi_100 x := by
  simpa [Mri_100.residual_top, Mri_100.bilinear_form_const_left] using abs_bilinear_form_le hL ⊤ x

theorem residual_linear_form_bound (theta_pos_1 : 0 < ϑ) (hz : scale_radius_condition z ϑ (r * ϑ)) (u : Mri_100 L) :
    matrix_family_bilinear_form z u = -(r * ϑ) * u.mul_volume_ball_le_lintegral_of_circle_average + ϑ * ∑ v : Fin (2 * r), matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have compact_product_measure_estimate := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => Mri_100.interval_integrable_step_pairing z u _ _
  have local_sq_error_cutoff_estimate : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a)) u =
      ϑ * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ theta_pos_1, div_le_iff₀ theta_pos_1]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [Mri_100.pairing_eq_integral_add_boundary (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => local_sq_error_cutoff_estimate k, compact_product_measure_estimate]
  congr 2 <;> push_cast <;> ring

theorem scale_radius_modular_transition (theta_pos_1 : 0 < ϑ) (hz : filtration_level_condition z R) (hr : R ≤ r * ϑ) : scale_radius_condition (z.modular_transition ϑ 0 theta_pos_1) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ theta_pos_1.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [Mri_100.rounded_filtration_step, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ theta_pos_1] at this
    rw [sub_zero]
    linarith

end Ari_102.PrimeLocalAnalysis.AverageEstimates
