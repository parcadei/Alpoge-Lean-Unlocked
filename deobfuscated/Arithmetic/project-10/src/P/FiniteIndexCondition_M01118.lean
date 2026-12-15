module
public import P.SizeRoot_M66928
public import P.WeierstrassAnalyticMeasure_M92204
public import P.ExpBoundOfScaleSeparation_M77767
public import P.WeierstrassMatrixMeasure_M34074
public import P.MeromorphicAnalyticConditionHolds_M57187
public import P.ModularRelationVanishes_M56232
public import P.ImLowerUnipotentSmul_M29611
public import P.MeromorphicMatrixConditionHolds_M26981

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

private lemma log_two_measure_constant : Nat.log 2 weierstrass_measure_index = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [weierstrass_measure_index]

private lemma weierstrass_measure_value : curve_measure_cutoff weierstrass_measure_index = 186 := by
  rw [curve_measure_cutoff, log_two_measure_constant]

theorem finite_index_condition_1 : szpiro_condition_5 := by
  have hC : 1 ≤ weierstrass_measure_index := by norm_num [weierstrass_measure_index]
  have h_loc_12139 : curve_measure_bound_1 (curve_measure_cutoff weierstrass_measure_index) :=
    weierstrass_analytic_measure weierstrass_measure_index hC meromorphic_weierstrass_condition_holds meromorphic_matrix_condition_holds
      weierstrass_matrix_measure meromorphic_analytic_condition_holds modular_relation_vanishes weierstrass_log_measure
  intro M w hM hw hinv m γ hγ
  have h := h_loc_12139 M w hM hw hinv m γ hγ
  rw [weierstrass_measure_value] at h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have exh_100 : 0 ≤ log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ (M : ℝ) ^ 2 * log (2 * M) := mul_nonneg (by positivity) exh_100
  have : ((186 : ℕ) : ℝ) * (M : ℝ) ^ 2 * log (2 * M) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hsq
  linarith

end Corollaries_1
