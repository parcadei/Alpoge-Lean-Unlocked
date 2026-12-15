module
public import P.RadicalLeFourPowLargestPrimeFactor_M94392

@[expose] public section

namespace w_arith.FiniteIndexFilters

private lemma pow_self_le_exp_mul_factorial (n : ℕ) :
    (n : ℝ) ^ n ≤ Real.exp n * n.factorial := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  exact (div_le_iff₀ hf).1 (Real.pow_div_factorial_le_exp _ n.cast_nonneg n)

theorem real_log_estimate_11 : logarithmic_bound_condition_1 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_log (pow_pos hpos n) (pow_self_le_exp_mul_factorial n)
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h
  linarith

end w_arith.FiniteIndexFilters
