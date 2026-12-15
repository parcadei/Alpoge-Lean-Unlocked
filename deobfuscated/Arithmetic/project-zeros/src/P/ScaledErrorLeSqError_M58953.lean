module

public import P.LeSuccIterateOfAbsLe_M19124

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem modular_error_identity {m k d : ℕ} (entry_bound_and_exists_pullback : k + (d + 1) = m) :
    modular_error m k ≤ 1 ∧ ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * modular_error m k ∧
      ((4 * m + k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * (1 - modular_error m k) := by
  have hm : (0 : ℝ≥0) < 5 * m := mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < m))
  have h2 : ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * modular_error m k := by
    unfold modular_error
    first
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ hm.ne'])
    | (field_simp)
    | (rw [mul_div_cancel₀ _ hm.ne'])
  refine ⟨?_, h2, ?_⟩
  · unfold modular_error
    rw [div_le_one hm]
    exact_mod_cast (by omega : m - k ≤ 5 * m)
  · rw [mul_tsub, mul_one, ← h2]
    refine eq_tsub_of_add_eq ?_
    have h4 : 4 * m + k + (m - k) = 5 * m := by omega
    exact_mod_cast h4

theorem scaled_error_le_sq_error {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ∧ 2 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ∧ 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  obtain ⟨continuous_matrix_eq_2, -, -⟩ := hT
  have integral_base_eq : (4 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) continuous_matrix_eq_2
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) integral_base_eq
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  refine ⟨Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num), ?_, Real.rpow_nonneg adj_101.le _⟩
  have hs : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith only [integral_base_eq])).2 (by linarith only [integral_base_eq])
  have h1 : (2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
    le_trans hs (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h2 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) / sc.T := by
    rw [← Real.rpow_sub_one adj_101.ne']
    congr 1
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 adj_101.le

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteMeasureSum
