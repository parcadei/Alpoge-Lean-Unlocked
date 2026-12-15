module
public import P.RootTranslationCondition_M10717
public import P.DerivWeierstrassPPrime_M60611
public import P.ExpNegPiLeOneDivTwenty_M27593

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1

theorem real_exponential_estimate : weierstrass_field_condition_1 := by
  intro Λ
  have ha : Λ.ω₂ / 2 ∉ Λ.lattice := Λ.ω₂_div_two_notMem_lattice
  have h_loc_13632 : 2 * (Λ.ω₂ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₂_mem_lattice
  have com_102 : 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 = 6 * Λ.sumInvPow (Λ.ω₂ / 2) 4 := by
    rw [← AnalyticDifferentiation_1.deriv_weierstrass_p_prime Λ _ ha,
      ComplexMagnitude.deriv_weierstrass_p_prime_2 Λ _ ha]
  refine ⟨AnalyticDifferentiation_1.weierstrass_second_deriv_half_period Λ ha h_loc_13632, fun ht => ?_⟩
  have hb := ComplexMagnitude.weierstrass_exponential_bound_3 Λ ht
  set t := |(Λ.ω₂ / Λ.ω₁).im| with h_arg_10601
  rw [com_102, norm_mul, neg_mul]
  set A := (‖Λ.ω₁‖ ^ 4)⁻¹ with hA
  set X := Real.exp (-(Real.pi * t)) with hX
  set E := Real.exp (-(2 * Real.pi * t)) with hE
  have h_ne_zero_861 : 0 ≤ A := by positivity
  have h_loc_24386 : 0 ≤ X := (Real.exp_pos _).le
  have h_le_4664 : E ≤ 1 / 20 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) ComplexMagnitude.exp_neg_pi_le_one_div_twenty
    nlinarith [Real.pi_pos]
  have hY : (1 - E)⁻¹ ≤ 20 / 19 := by
    have hpos : 0 < 1 - E := by linarith
    have h1 : (1 - E)⁻¹ * (1 - E) = 1 := inv_mul_cancel₀ hpos.ne'
    have h0 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr hpos.le
    nlinarith
  have h_mem_1528 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr (by linarith)
  have hP : Real.pi ^ 4 ≤ 99 := by
    have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
    norm_num at this
    linarith
  have hP0 : 0 ≤ Real.pi ^ 4 := by positivity
  have key : 160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹ ≤ 10 ^ 4 := by
    have := mul_le_mul hP hY h_mem_1528 (by norm_num)
    nlinarith
  have hnorm : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [hnorm]
  calc 6 * ‖Λ.sumInvPow (Λ.ω₂ / 2) 4‖ ≤ 6 * (A * (40 / 9 * Real.pi ^ 4) * (2 * (X * (1 - E)⁻¹))) := by
        linarith
    _ = A * X * (160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹) := by ring
    _ ≤ A * X * 10 ^ 4 := mul_le_mul_of_nonneg_left key (mul_nonneg h_ne_zero_861 h_loc_24386)
    _ = 10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * X := by rw [hA, div_eq_mul_inv]; ring

end Corollaries_1.zilber_pink_conjecture_1
