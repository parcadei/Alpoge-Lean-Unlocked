module

public import P.NegMulErrorBound_M48366
public import P.LocalComponentLifting_M51577

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PeriodBounds

open com_125

theorem lex_product_le {T : ℝ} (hT : 1 ≤ T) :
    int_to_lex_product (T ^ (-3 : ℝ)) (T ^ (1 / 2 : ℝ)) ≤ 2 * T ^ (-(9 / 8) : ℝ) := by
  have adj_101 : 0 < T := lt_of_lt_of_le one_pos hT
  have h1 : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4) : ℝ) := by
    rw [← Real.rpow_mul adj_101.le]; norm_num
  have h2 : T ^ (-3 : ℝ) * T ^ (1 / 2 : ℝ) = T ^ (-(5 / 2) : ℝ) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have h3 : T ^ (-(5 / 2) : ℝ) ≤ T ^ (-(9 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : (2 * T ^ (-(9 / 8) : ℝ)) ^ 2 = 4 * T ^ (-(9 / 4) : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul adj_101.le]; norm_num
  unfold int_to_lex_product
  rw [h1, h2]
  calc Real.sqrt (3 * T ^ (-(9 / 4) : ℝ) + T ^ (-(5 / 2) : ℝ))
      ≤ Real.sqrt ((2 * T ^ (-(9 / 8) : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt; rw [h4]; linarith
    _ = 2 * T ^ (-(9 / 8) : ℝ) := Real.sqrt_sq (by positivity)

theorem scale_product_error_le {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {r : ℕ} {ρ₀ : ℝ≥0} (hρ : (r : ℝ) + ρ₀ ≤ sc.T) :
    ((r : ℝ) + ρ₀) * (2 * int_to_lex_product (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have h_loc_15676 : (10 : ℝ) ^ 5000 ≤ sc.T := aev_102.1
  have h_le_2584 : (4 : ℝ) ^ 9 ≤ sc.T := by
    have a : (4 : ℝ) ^ 9 ≤ 10 ^ 6 := by norm_num
    have b : (10 : ℝ) ^ 6 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact a.trans (b.trans h_loc_15676)
  have hT : 1 ≤ sc.T := le_trans (by norm_num) h_le_2584
  have adj_101 : 0 < sc.T := lt_of_lt_of_le one_pos hT
  have hw : 0 ≤ (r : ℝ) + ρ₀ := by positivity
  have hk := lex_product_le hT
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 9 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) h_le_2584 (by norm_num : (0 : ℝ) ≤ 1 / 9)
    have e : ((4 : ℝ) ^ 9) ^ (1 / 9 : ℝ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [e] at h
  have h5 : sc.T ^ (1 / 9 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hsplit : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) * sc.T ^ (-(1 / 8) : ℝ) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [← Real.rpow_add adj_101]; norm_num
  have height_bound_prod : sc.T * sc.T ^ (-(9 / 8) : ℝ) = sc.T ^ (-(1 / 8) : ℝ) := by
    rw [show sc.T * sc.T ^ (-(9 / 8) : ℝ) = sc.T ^ (1 : ℝ) * sc.T ^ (-(9 / 8) : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add adj_101]; norm_num
  calc ((r : ℝ) + ρ₀) * (2 * int_to_lex_product (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)))
      ≤ sc.T * (2 * (2 * sc.T ^ (-(9 / 8) : ℝ))) := by
        apply mul_le_mul hρ (by linarith) (by
          have := Real.sqrt_nonneg (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * sc.T ^ (1 / 2 : ℝ))
          unfold int_to_lex_product; positivity) adj_101.le
    _ = 4 * sc.T ^ (-(1 / 8) : ℝ) := by rw [← height_bound_prod]; ring
    _ ≤ sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) * sc.T ^ (-(1 / 8) : ℝ) := by
        apply mul_le_mul_of_nonneg_right (h4.trans h5) (by positivity)
    _ = prime_power_residue_family_condition.neg_mul_error_bound sc 5 := hsplit.symm

end ExtendedRiemannHypothesis_1.complex_period_condition.PeriodBounds
