module

public import P.SizeRoot_M66928
public import P.IntegerCurveMeasureProperty_M58097

@[expose] public section

namespace Corollaries_1

open Real

private lemma log_two_measure_constant : Nat.log 2 weierstrass_measure_index = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [weierstrass_measure_index]

private lemma weierstrass_measure_constant_value : measure_scale_5 = 178560 := by
  rw [measure_scale_5, curve_measure_cutoff, log_two_measure_constant]

private lemma weierstrass_bound_of_bounded_constant {C : ℕ} (hC : C ≤ 200000) (h : uniform_curve_bound_condition C) : exists_period_pair_with_log_bound := by
  intro W L M f a hΔ hL hM hE hf
  obtain ⟨c, hc1, hc, hP⟩ := h W L M f a hΔ hL hM hE hf
  refine ⟨c, hc1, hc.trans ?_, hP⟩
  have exh_100 : 0 ≤ log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hC' : (C : ℝ) ≤ 200000 := by exact_mod_cast hC
  exact mul_le_mul_of_nonneg_right hC' exh_100

theorem integral_curve_log_estimate : exists_period_pair_with_log_bound :=
  weierstrass_bound_of_bounded_constant (by rw [weierstrass_measure_constant_value]; norm_num) integer_curve_measure_property

end Corollaries_1
