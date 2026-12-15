module
public import P.IterationBound_M55102
public import P.HasSumPrimePowerSeriesPow_M65625

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open countable_homogeneous_zero_sets EisensteinSeries ModularForm

theorem weierstrass_matrix_measure : curve_volume_condition := by
  refine ⟨![fun q => analytic_series_term 3 240 q ^ 3, fun q => analytic_series_term 5 (-504) q ^ 2],
    ![fun n => PowerSeries.coeff n (prime_power_series 3 240 ^ 3),
      fun n => PowerSeries.coeff n (prime_power_series 5 (-504) ^ 2)], ?_, ?_, ?_, ?_⟩
  · intro i q hq
    fin_cases i
    · exact has_sum_prime_power_series_pow (k := 3) (by norm_num) 240 3 hq
    · exact has_sum_prime_power_series_pow (k := 5) (by norm_num) (-504) 2 hq
  · intro i γ τ
    fin_cases i
    · change analytic_series_term 3 240 _ ^ 3 = _ * analytic_series_term 3 240 _ ^ 3
      rw [q_series_eq_eisenstein_four, q_series_eq_eisenstein_four, modular_form_transform_1 E₄ γ τ]
      ring
    · change analytic_series_term 5 (-504) _ ^ 2 = _ * analytic_series_term 5 (-504) _ ^ 2
      rw [q_series_eq_eisenstein_six, q_series_eq_eisenstein_six, modular_form_transform_1 E₆ γ τ]
      ring
  · intro i Y hY h_le_6454 q hq
    fin_cases i
    · refine (norm_q_series_pow_le (k := 3) (by norm_num) 240 (m := 3) (by norm_num) hY h_le_6454
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold weierstrass_measure_index
      push_cast
      norm_num [Nat.factorial]
    · refine (norm_q_series_pow_le (k := 5) (by norm_num) (-504) (m := 2) (by norm_num) hY h_le_6454
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold weierstrass_measure_index
      push_cast
      norm_num [Nat.factorial]
  · intro D c hc
    refine countable_polynomial_zero_preimage (u0 := fun q => analytic_series_term 3 240 q ^ 3)
      (u1 := fun q => analytic_series_term 5 (-504) q ^ 2) ?_ (fun r => ?_) D c hc
    · refine countable_zeros_in_unit_disk
        (a := fun n => ((PowerSeries.coeff n (prime_power_series 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => has_sum_prime_power_series_pow (k := 5) (by norm_num) (-504) 2 hq
      have h0 := congrFun h 0
      simp [constant_coeff_prime_series_pow] at h0
    · refine countable_zeros_in_unit_disk
        (a := fun n => ((PowerSeries.coeff n (prime_power_series 3 240 ^ 3) : ℤ) : ℂ) -
          r * ((PowerSeries.coeff n (prime_power_series 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => ?_
      · have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [constant_coeff_prime_series_pow, coeff_one_prime_power_series_pow, Pi.zero_apply] at h0 h1
        push_cast at h0 h1
        have hr : r = 1 := by linear_combination -h0
        rw [hr] at h1
        norm_num at h1
      · convert (has_sum_prime_power_series_pow (k := 3) (by norm_num) 240 3 hq).sub
          ((has_sum_prime_power_series_pow (k := 5) (by norm_num) (-504) 2 hq).mul_left r) using 1
        ext n
        ring

end Corollaries_1
