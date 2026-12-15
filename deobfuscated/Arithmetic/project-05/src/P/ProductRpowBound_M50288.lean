module
public import P.FiniteEvaluationCondition_M00949

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

namespace prime_factor_count_bound

theorem nat_abs_eval_le (f : ℤ[X]) {H m X : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (hm : 1 ≤ m) (h_loc_7353 : m ≤ X) :
    (f.eval ((m : ℕ) : ℤ)).natAbs ≤ (f.natDegree + 1) * H * X ^ f.natDegree := by
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i * (m : ℤ) ^ i).natAbs
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), H * X ^ f.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have hc : (f.coeff i).natAbs ≤ H := by
            have h := hH i
            rw [← Int.natCast_natAbs] at h
            exact_mod_cast h
          exact Nat.mul_le_mul hc ((Nat.pow_le_pow_left h_loc_7353 i).trans
            (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    _ = (f.natDegree + 1) * H * X ^ f.natDegree := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

theorem product_rpow_bound {A Y t : ℝ} (hA : 1 ≤ A) (hY : 0 ≤ Y) (mem_base_of_mem_dvr_localizations : t ≤ 1) :
    (A * Y) ^ t ≤ A * Y ^ t := by
  rw [Real.mul_rpow (by linarith) hY]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY _)
  calc A ^ t ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA mem_base_of_mem_dvr_localizations
    _ = A := Real.rpow_one A

end prime_factor_count_bound

open prime_factor_count_bound in
theorem prime_factor_bound_of_finite_evaluation (hO : finite_evaluation_condition) : prime_factor_count_bound := by
  intro f H N hr hN hH m X hm h_loc_7353 h0
  set r := f.natDegree with h_arg_1849
  set n := (f.eval ((m : ℕ) : ℤ)).natAbs with h_arg_13580
  have hn : 1 ≤ n := Int.natAbs_pos.mpr h0
  have hM : 1 ≤ 4 * r * N := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 4) hr) hN
    omega
  have h_loc_12522 := hO 2 (4 * r * N) n hM hn
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h_loc_19003 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_loc_3178 : (((4 * r * N : ℕ) : ℝ)) = 4 * r * N := by push_cast; ring
  have exc_101 : (0 : ℝ) ≤ 1 / ((4 * r * N : ℕ) : ℝ) := by positivity
  have mem_base_of_mem_dvr_localizations : 1 / ((4 * r * N : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hM
  have hle : (n : ℝ) ≤ ((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r := by
    have h := nat_abs_eval_le f hH hm h_loc_7353
    have h' : (n : ℝ) ≤ ((r + 1 : ℝ) * H) * (X : ℝ) ^ r := by exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA : (1 : ℝ) ≤ (r + 1 : ℝ) * (H + 1) := by
    have h1 : (1 : ℝ) ≤ r + 1 := by linarith
    have h2 : (1 : ℝ) ≤ H + 1 := by have := (Nat.cast_nonneg H : (0 : ℝ) ≤ H); linarith
    nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) = (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX, h_loc_3178]
    congr 1
    field_simp
  have hC : (0 : ℝ) ≤ (two_parameter_polynomial_degree_bound 2 (4 * r * N) : ℝ) := Nat.cast_nonneg _
  calc (2 : ℝ) ^ n.primeFactors.card
        ≤ (two_parameter_polynomial_degree_bound 2 (4 * r * N) : ℝ) * (n : ℝ) ^ (1 / ((4 * r * N : ℕ) : ℝ)) := by
          simpa using h_loc_12522
    _ ≤ (two_parameter_polynomial_degree_bound 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * (X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle exc_101) hC
    _ ≤ (two_parameter_polynomial_degree_bound 2 (4 * r * N) : ℝ) *
          (((r + 1 : ℝ) * (H + 1)) * ((X : ℝ) ^ r) ^ (1 / ((4 * r * N : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (product_rpow_bound hA (by positivity) mem_base_of_mem_dvr_localizations) hC
    _ = (polynomial_degree_cutoff r H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ))) := by
          rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, polynomial_degree_cutoff]
          push_cast
          ring

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
