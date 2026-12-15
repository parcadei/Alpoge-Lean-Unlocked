module
public import P.BoundedAdjointLatticeOfIntertwining_M47958

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates

namespace mangoldt_nonprime_series_bound

def von_mangoldt_off_primes (n : ℕ) : ℝ := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem prime_weight_nonneg (n : ℕ) : 0 ≤ von_mangoldt_off_primes n := by
  unfold von_mangoldt_off_primes
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem summable_prime_weight_div : Summable fun n : ℕ => von_mangoldt_off_primes n / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (0 : ZMod 1)
  convert h using 2 with n
  unfold von_mangoldt_off_primes
  congr 1
  split_ifs
  · rfl
  · simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]

theorem valuation_monomial_nonneg (x : ℝ) (n : ℕ) : 0 ≤ von_mangoldt_off_primes n / (n : ℝ) ^ x :=
  div_nonneg (prime_weight_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) x)

theorem integral_mul_shift_bound (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    von_mangoldt_off_primes n / (n : ℝ) ^ x ≤ von_mangoldt_off_primes n / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [von_mangoldt_off_primes]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_left (prime_weight_nonneg n) hpos
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le h1 hx

end mangoldt_nonprime_series_bound

open mangoldt_nonprime_series_bound in
theorem mangoldt_nonprime_series_estimate : mangoldt_nonprime_series_bound := by
  refine ⟨∑' n : ℕ, von_mangoldt_off_primes n / (n : ℝ), fun x hx => ?_⟩
  have hs : Summable fun n : ℕ => von_mangoldt_off_primes n / (n : ℝ) ^ x :=
    Summable.of_nonneg_of_le (valuation_monomial_nonneg x) (integral_mul_shift_bound x hx.le) summable_prime_weight_div
  exact ⟨hs, hs.tsum_le_tsum (integral_mul_shift_bound x hx.le) summable_prime_weight_div⟩

end w_arith.FinitePolynomialEstimates
