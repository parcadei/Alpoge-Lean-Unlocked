module
public import P.PowLeDescFactorialRadicalMulConstant_M04881
public import P.RadicalLeFourPow_M81424
public import P.LeFactorialPadicValAddLog_M30681
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

def prime_factor_cutoff (k : ℕ) : ℕ := max 100 (257 * k + 1)

private theorem twice_le_two_pow_add_two : ∀ k : ℕ, 2 * k ≤ 2 ^ k + 2
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := twice_le_two_pow_add_two (k + 1)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e1] at ih
    rw [e2]
    linarith

private theorem twice_binary_log_le_add_two (b : ℕ) : 2 * Nat.log 2 b ≤ b + 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h1 := Nat.pow_log_le_self 2 hb
    have h2 := twice_le_two_pow_add_two (Nat.log 2 b)
    linarith

theorem prime_threshold_monotone : Monotone prime_factor_cutoff := by
  intro a b hab
  exact max_le_max le_rfl (by omega)

theorem primrec_prime_threshold : Primrec prime_factor_cutoff := by
  unfold prime_factor_cutoff
  exact Primrec.nat_max.comp (Primrec.const 100)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 257) Primrec.id) (Primrec.const 1))

theorem descending_factorial_prime_estimate {K : ℕ → ℕ → ℕ → ℕ} (hK : ternary_polynomial_bound_spec K) (n m b : ℕ)
    (hn : prime_factor_cutoff (K 100 (Nat.factorial 100) 1) ≤ n) (hm : 100 ≤ m) (hmn : 2 * m < n)
    (exh_100 : (m : ℝ) ≤ 10 * Real.logb 2 n) (hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b)
    (hdvd : b.factorial ∣ n.descFactorial m) : False := by
  set k := K 100 (Nat.factorial 100) 1
  have h_le_4767 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have analytic_bound_of_normalizer_reduction : 257 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have h_loc_15966 : (257 : ℝ) * k + 1 ≤ n := by exact_mod_cast analytic_bound_of_normalizer_reduction
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmn' : m ≤ n := by omega
  have hD : n.descFactorial m ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have h_loc_18083 : n.descFactorial 100 ∣ n.descFactorial m :=
    Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hm)
  have h_loc_1568 : naturalRadical_1 (n.descFactorial 100) ≤ naturalRadical_1 (n.descFactorial m) := by
    unfold naturalRadical_1
    apply Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h_loc_18083 hD)
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have h4 := radical_le_four_pow_1 hp
  have hei_109 := pow_le_desc_factorial_radical_mul_constant hK (j := 100) (by norm_num) n h_le_4767
  have hA : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (4 : ℝ) ^ b := by
    have h_loc_7723 : (naturalRadical_1 (n.descFactorial 100) : ℝ) ≤ (naturalRadical_1 (n.descFactorial m) : ℝ) := by
      exact_mod_cast h_loc_1568
    have h_loc_2751 : (naturalRadical_1 (n.descFactorial m) : ℝ) ≤ ((4 ^ b : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at hei_109 h_loc_2751
    calc (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (naturalRadical_1 (n.descFactorial 100) : ℝ) := hei_109
      _ ≤ (k : ℝ) * (4 : ℝ) ^ b := mul_le_mul_of_nonneg_left (h_loc_7723.trans h_loc_2751) matrix_comparison_of_local_data
  have hv1 : padicValNat 2 b.factorial ≤ padicValNat 2 (n.descFactorial m) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← padicValNat_dvd_iff_le hD]
    exact pow_padicValNat_dvd.trans hdvd
  have polynomial_span_condition_holds := padic_val_desc_factorial_le hmn'
  have h_le_6051 := le_factorial_padic_val_add_log b
  have hlb := twice_binary_log_le_add_two b
  have hb : b ≤ 2 * m + 2 * Nat.log 2 n + 4 := by omega
  have hln : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have := Real.natLog_le_logb n 2
    simpa using this
  have h_mem_1178 : (b : ℝ) ≤ Real.logb 2 n * 22 + 4 := by
    have : (b : ℝ) ≤ 2 * m + 2 * (Nat.log 2 n : ℝ) + 4 := by exact_mod_cast hb
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h_loc_22911 : (2 : ℝ) ^ (8 : ℝ) = 256 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h_loc_1004 : (4 : ℝ) ^ b ≤ 256 * (n : ℝ) ^ (44 : ℝ) := by
    calc (4 : ℝ) ^ b = (2 : ℝ) ^ ((2 * b : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_mul]
          norm_num
      _ ≤ (2 : ℝ) ^ (Real.logb 2 n * 44 + 8) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith
      _ = 256 * (n : ℝ) ^ (44 : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hnpos, h_loc_22911]
          ring
  have hsplit : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) = (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have h_loc_15676 : (n : ℝ) ≤ (n : ℝ) ^ ((109 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h_lt_769 : 0 < (n : ℝ) ^ (44 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hmid : (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) ≤ (n : ℝ) ^ (44 : ℝ) * (256 * k) := by
    have h1 := hA.trans (mul_le_mul_of_nonneg_left h_loc_1004 matrix_comparison_of_local_data)
    rw [hsplit] at h1
    linarith
  have h_loc_18716 := le_of_mul_le_mul_left hmid h_lt_769
  linarith

end Corollaries_1
