module
public import P.BivariateLift_M08967

@[expose] public section

namespace w_arith.FinitePolynomialEstimates

namespace binary_form_radical_lower_bound

theorem one_le_natural_radical (m : ℕ) : (1 : ℝ) ≤ (AbcStatement_1.naturalRadical_1 m : ℝ) := by
  have h : 0 < AbcStatement_1.naturalRadical_1 m := by
    unfold AbcStatement_1.naturalRadical_1
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem regularized_power_le_exp {E c H R : ℝ} (hE : 0 ≤ E) (hc : 0 ≤ c) (hH : 0 < H) (hR : 1 ≤ R)
    (h_loc_17868 : c ≤ Real.log H → E * Real.log H ≤ Real.log R) :
    Real.exp (-(E * c)) * H ^ E ≤ R := by
  rw [Real.rpow_def_of_pos hH, ← Real.exp_add]
  by_cases h_mem_1800 : c ≤ Real.log H
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp (Real.log R) := by
          apply Real.exp_le_exp.mpr
          have := h_loc_17868 h_mem_1800
          nlinarith [mul_nonneg hE hc]
      _ = R := Real.exp_log (by linarith)
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp h_mem_1800)) hE]
      _ = 1 := Real.exp_zero
      _ ≤ R := hR

end binary_form_radical_lower_bound

open binary_form_radical_lower_bound in
theorem binary_form_radical_lower_bound_1 : binary_form_radical_lower_bound := by
  intro n δ A hn hδ hA h_loc_17868 g exists_weighted_homogeneous_monic_relation hsep B hB a b hab eva_108
  have hb : b ≠ 0 := left_ne_zero_of_mul eva_108
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  have hH : 0 < max |(a : ℝ)| |(b : ℝ)| := lt_of_lt_of_le one_pos (hb1.trans (le_max_right _ _))
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left 1 _)).trans (hB 0)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : 0 ≤ (n : ℝ) - 1 - δ := by linarith
  have hc : 0 ≤ A * (1 + B) := mul_nonneg hA (by linarith)
  have key := regularized_power_le_exp hE hc hH (one_le_natural_radical _)
    (h_loc_17868 g exists_weighted_homogeneous_monic_relation hsep B hB a b hab eva_108)
  simpa only [mul_assoc] using key

end w_arith.FinitePolynomialEstimates
