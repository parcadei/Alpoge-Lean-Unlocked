module

public import P.RationalMatrixAlgebraConditions_M09698

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteLogSums_1

open ExtendedRiemannHypothesis_1.Filter

def scale_cutoff (K : ℝ) (m : ℕ) : ℕ := 4 * m + ⌈Real.logb 2 K⌉₊

theorem geometric_growth_le_dyadic_pow {K : ℝ} (hK : 0 < K) (m : ℕ) : 16 ^ m * K ≤ (2 : ℝ) ^ scale_cutoff K m := by
  have h1 : K ≤ (2 : ℝ) ^ ⌈Real.logb 2 K⌉₊ := by
    calc K = (2 : ℝ) ^ Real.logb 2 K := (Real.rpow_logb (by norm_num) (by norm_num) hK).symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 K⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  have h_lt_382 : (2 : ℝ) ^ (4 * m) = 16 ^ m := by rw [pow_mul]; norm_num
  rw [scale_cutoff, pow_add, h_lt_382]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem exists_dyadic_scale_family {K : ℝ} (hK : 1 ≤ K) (m b : ℕ) :
    denominator_growth_condition K (fun i : Fin (m + 1) => 2 ^ (b + (m - (i : ℕ)) * scale_cutoff K m)) := by
  intro i
  set d := scale_cutoff K m with h_arg_11332
  have hK0 : 0 ≤ K := by linarith
  have hd : 16 ^ m * K ≤ (2 : ℝ) ^ d := geometric_growth_le_dyadic_pow (by linarith) m
  have hm1 : ((m : ℝ) + 1) ≤ 2 ^ m := by
    have : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast this
  have h_loc_5629 : ∀ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (((2 ^ (b + (m - (l : ℕ)) * d) : ℕ)) : ℝ) * K ≤
        (((2 ^ (b + (m - (i : ℕ)) * d) : ℕ)) : ℝ) / ((m : ℝ) + 1) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have intermediate_valuation_condition_holds_2 : (i : ℕ) < l := hl
    have hlm : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.2
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : b + (m - (i : ℕ)) * d = (b + (m - (l : ℕ)) * d) + ((l : ℕ) - i) * d := by
      have : m - (i : ℕ) = (m - (l : ℕ)) + ((l : ℕ) - i) := by omega
      rw [this, add_mul, add_assoc]
    have hch : ((l : ℕ).choose i : ℝ) ≤ 2 ^ m := by
      have h2 : 2 ^ (l : ℕ) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hlm
      exact_mod_cast (Nat.choose_le_two_pow (l : ℕ) i).trans h2
    have h3 : (3 : ℝ) ^ ((l : ℕ) - i) ≤ 4 ^ m :=
      calc (3 : ℝ) ^ ((l : ℕ) - i) ≤ 4 ^ ((l : ℕ) - i) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    have hdl : (2 : ℝ) ^ d ≤ 2 ^ (((l : ℕ) - i) * d) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left d (by omega))
    have hA : ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * ((m : ℝ) + 1) ≤ 16 ^ m := by
      calc ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * ((m : ℝ) + 1) ≤ 2 ^ m * 4 ^ m * 2 ^ m :=
            mul_le_mul (mul_le_mul hch h3 (by positivity) (by positivity)) hm1 (by positivity) (by positivity)
        _ = 16 ^ m := by rw [← mul_pow, ← mul_pow]; norm_num
    push_cast
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, pow_add (2 : ℝ) (b + (m - (l : ℕ)) * d) (((l : ℕ) - i) * d), le_div_iff₀ (by positivity)]
    set Q : ℝ := (2 : ℝ) ^ (b + (m - (l : ℕ)) * d) with hQ
    have h_ne_zero_368 : 0 < Q := by positivity
    calc ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q * K * ((m : ℝ) + 1)
        = (((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * ((m : ℝ) + 1)) * (Q * K) := by ring
      _ ≤ 16 ^ m * (Q * K) := mul_le_mul_of_nonneg_right hA (mul_nonneg h_ne_zero_368.le hK0)
      _ = Q * (16 ^ m * K) := by ring
      _ ≤ Q * 2 ^ d := mul_le_mul_of_nonneg_left hd h_ne_zero_368.le
      _ ≤ Q * 2 ^ (((l : ℕ) - i) * d) := mul_le_mul_of_nonneg_left hdl h_ne_zero_368.le
  have hc : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) ≤ (m : ℝ) + 1 := by
    have := (Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) (fun l => i < l)).trans
      (by simp : (Finset.univ : Finset (Fin (m + 1))).card ≤ m + 1)
    exact_mod_cast this
  calc _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
        (((2 ^ (b + (m - (i : ℕ)) * d) : ℕ)) : ℝ) / ((m : ℝ) + 1) := Finset.sum_le_sum h_loc_5629
    _ = ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) *
        ((((2 ^ (b + (m - (i : ℕ)) * d) : ℕ)) : ℝ) / ((m : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) * ((((2 ^ (b + (m - (i : ℕ)) * d) : ℕ)) : ℝ) / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

end ExtendedRiemannHypothesis_1.Filter.FiniteLogSums_1
