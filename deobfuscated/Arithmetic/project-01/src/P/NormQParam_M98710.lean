import Mathlib
import P.DistLeOfRareResidueError_M16618
set_option autoImplicit false

namespace MatrixSubmoduleGeometry

private lemma norm_q_param_1 (x : ℝ) : ‖eval_product_coeff_relation x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eval_product_coeff_relation, h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_period_uniformization_le {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (y : ι → ℝ)
    {f : (ι → ℝ) → ℂ} {β : ℝ} (hb : ∀ x, ‖f x‖ ≤ β) (p : ι → ℝ) : ‖PeriodUniformization E y f p‖ ≤ β := by
  rw [PeriodUniformization, norm_mul, norm_q_param_1, one_mul]
  exact hb _

private lemma complex_action_of_real {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : exists_uniform_bound_of_small_sq_integral J (t : ℂ) w = t • w := by
  simp [exists_uniform_bound_of_small_sq_integral]

theorem root_pairing_of_binary_map : binary_lie_comparison_property → root_pairing_trichotomy_2 := by
  intro hA2 ι _ _ E J f β q w hf hb hs hz t
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => PeriodUniformization E (q + (⌊t⌋ : ℝ) • w) f (exists_uniform_bound_of_small_sq_integral J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * exists_bounded_radical_certificate E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have h_diff_80 : Differentiable ℂ F := hF ▸ hf.exists_uniform_residue_bound (q + (⌊t⌋ : ℝ) • w) w
  have h_ne_zero_193 : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * exists_bounded_radical_certificate E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    exact mul_le_mul_of_nonneg_right (norm_period_uniformization_le E _ hb _) (Real.exp_pos _).le
  have hF0 : ∀ j : ℤ, F j = 0 := by
    intro j
    have hc : exists_uniform_bound_of_small_sq_integral J ((j : ℤ) : ℂ) w = (j : ℝ) • w := by
      rw [← complex_action_of_real J (j : ℝ) w]; norm_cast
    have hp : (j : ℝ) • w + (q + (⌊t⌋ : ℝ) • w) = q + (((j + ⌊t⌋ : ℤ) : ℝ)) • w := by
      push_cast; rw [add_smul]; abel
    rw [hF]
    simp only [hc, PeriodUniformization, hp, hz, mul_zero, zero_mul]
  have key := hA2 F β (exists_bounded_radical_certificate E J w) hs h_diff_80 h_ne_zero_193 hF0 (Int.fract t) (Int.fract_nonneg t)
    (Int.fract_lt_one t).le
  have h_loc_6618 : ‖F ((Int.fract t : ℝ) : ℂ)‖ =
      ‖f (q + t • w)‖ * Real.exp (Real.pi * Int.fract t ^ 2 * exists_bounded_radical_certificate E J w / 2) := by
    have hp : Int.fract t • w + (q + (⌊t⌋ : ℝ) • w) = q + t • w := by
      rw [add_left_comm, ← add_smul, Int.fract_add_floor]
    rw [hF]
    simp only [complex_action_of_real, PeriodUniformization, hp, norm_mul, norm_q_param_1, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h_loc_6618] at key
  exact le_of_mul_le_mul_right key (Real.exp_pos _)

end MatrixSubmoduleGeometry
