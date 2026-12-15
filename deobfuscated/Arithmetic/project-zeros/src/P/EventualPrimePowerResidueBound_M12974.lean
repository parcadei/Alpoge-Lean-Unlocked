module
public import P.RationalMatrixAlgebraConditions_M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.NonnegativeMeasureBounds_1

open com_125

theorem eventual_prime_power_residue_bound (C : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : RationalUltrascale) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    4 * (20 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 2 * Θ ^ 2 →
        prime_power_residue_family_condition.neg_mul_error_bound sc 5 + x * (4 * (20 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ)))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
  refine ⟨729 * (C + 4), fun c hc sc Θ hΘ h_loc_18456 => ?_⟩
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_loc_18456
  set y : ℝ := sc.T ^ ((1 : ℝ) / 729) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos adj_101 _
  have ten_101 : ∀ k : ℕ, sc.T ^ (-((1 : ℝ) / 729 * k)) = (y ^ k)⁻¹ := by
    intro k
    rw [Real.rpow_neg adj_101.le, hy, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
  have h_loc_12115 : sc.T ^ (-(1 / 81 : ℝ)) = (y ^ 9)⁻¹ := by
    rw [← ten_101]; norm_num
  have integral_polynomial_hypothesis_of_aux_conditions : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = (y ^ 3)⁻¹ := by
    rw [← ten_101]; unfold prime_power_residue_family_condition.neg_mul_error_bound; norm_num
  have eval_zero_combination_eq_sq : prime_power_residue_family_condition.neg_mul_error_bound sc 6 = (y ^ 1)⁻¹ := by
    rw [← ten_101]; unfold prime_power_residue_family_condition.neg_mul_error_bound; norm_num
  have h_loc_22316 : Θ ^ (C + 4) ≤ y := by
    have h1 : (Θ ^ c) ^ ((1 : ℝ) / 729) ≤ y := Real.rpow_le_rpow (by positivity) h_loc_18456 (by norm_num)
    have h2 : (Θ ^ c) ^ ((1 : ℝ) / 729) = Θ ^ ((c : ℝ) / 729) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      ring
    have h3 : Θ ^ (((C + 4 : ℕ) : ℝ)) ≤ Θ ^ ((c : ℝ) / 729) := by
      apply Real.rpow_le_rpow_of_exponent_le h_le_5806
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : (C + 4) * 729 ≤ c)
    rw [Real.rpow_natCast] at h3
    rw [h2] at h1
    linarith
  have hPc : 1 ≤ Θ ^ C := one_le_pow₀ h_le_5806
  have h_le_4227 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
  have h_le_1350 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
  have hy1 : Θ ^ C * Θ ^ 4 ≤ y := by rw [← pow_add]; exact h_loc_22316
  have submodule_geometry_eq : Θ ^ 4 ≤ Θ ^ C * Θ ^ 4 := le_mul_of_one_le_left (by positivity) hPc
  have h_loc_2486 : Θ ^ C ≤ y := by nlinarith
  have h_loc_19667 : 2 * Θ ^ 2 ≤ Θ ^ 4 := by nlinarith [show Θ ^ 4 = Θ ^ 2 * Θ ^ 2 by ring]
  have hxy : 2 * Θ ^ 2 ≤ y := by linarith
  have h_le_74 : 100 ≤ y := by nlinarith
  have h_ne_zero_1100 : y ≤ y ^ 6 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_823 : 0 ≤ y ^ 6 := by positivity
  have hz : 0 ≤ (y ^ 9)⁻¹ := by positivity
  have a3 : (y ^ 3)⁻¹ = y ^ 6 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have a1 : (y ^ 1)⁻¹ = y ^ 8 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have h_mem_1597 : 80 * y ^ 6 + 4 * Θ ^ C ≤ 84 * y ^ 6 := by linarith
  have h_le_4208 : 85 * y ^ 7 ≤ y ^ 8 := by
    have e : y ^ 8 = y ^ 7 * y := by ring
    rw [e]
    nlinarith [pow_nonneg hy0.le 7]
  have h_le_6345 : y ^ 6 ≤ y ^ 7 := by
    have e : y ^ 7 = y ^ 6 * y := by ring
    rw [e]
    nlinarith
  constructor
  · rw [integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, h_loc_12115, a3, a1]
    have h_le_8045 : 0 ≤ y ^ 7 := by positivity
    have shifted_commutator_sandwich_eq_zero : 80 * y ^ 6 + 4 * Θ ^ C ≤ y ^ 8 := by linarith
    calc 4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹) = (80 * y ^ 6 + 4 * Θ ^ C) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero hz
  · intro x hx0 hx
    rw [integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq, h_loc_12115, a3, a1]
    have s1 : x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y * (84 * y ^ 6) :=
      mul_le_mul (by linarith) h_mem_1597 (by positivity) (by linarith)
    have key : y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y ^ 8 := by
      have e : y * (84 * y ^ 6) = 84 * y ^ 7 := by ring
      linarith
    calc y ^ 6 * (y ^ 9)⁻¹ + x * (4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹))
        = (y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C)) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right key hz

end ExtendedRiemannHypothesis_1.Filter.NonnegativeMeasureBounds_1
