module
public import P.AnalyticTruncationOrder_M64584

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily

open Real

private lemma norm_scaled_root_of_unity_le_one {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) (n j : ℕ) :
    ‖(r : ℂ) * Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ ≤ 1 := by
  have h : ‖Complex.exp (2 * π * Complex.I * (j : ℕ) / n)‖ = 1 := by
    rw [Complex.norm_exp]
    have : (2 * π * Complex.I * (j : ℕ) / n : ℂ).re = 0 := by
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    rw [this, Real.exp_zero]
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  linarith

theorem analytic_sampling_condition : analytic_differential_condition_36 := by
  intro h_arg_4340 h_le_7493 Φ Y M ε r n₁ n₂ hn₁ hY hn₂ hr0 hr h_arg_7874 h_arg_12900 h_loc_3734 h_arg_12729 t s ht hs
  have h_loc_21983 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁.pos
  have htY : |t.im| ≤ Y := by
    refine ht.trans (le_trans ?_ hY)
    rw [div_le_one (by linarith)]
    exact h_loc_21983
  refine h_le_7493 (Φ t) r M _ n₂ hn₂ hr0 hr (h_arg_12900 t htY) (fun s hs => (h_loc_3734 t s htY hs).2) ?_ s hs
  intro j hj
  have hsj := norm_scaled_root_of_unity_le_one hr0 hr n₂ j
  exact h_arg_4340 (fun t => Φ t _) Y M ε n₁ hn₁ hY (h_arg_7874 _ hsj) (fun t ht => h_loc_3734 t _ ht hsj)
    (fun i hi => h_arg_12729 i hi j hj) t ht

end Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily
