module
public import P.NaturalBound_M34985

@[expose] public section

namespace w_arith.FiniteIndexFilters

namespace doubling_gap_for_cubic_square_solutions

theorem pell_cross_product_identity {B D a c a' c' : ℤ} (h : D * c ^ 2 = B * a ^ 2 + 1)
    (h' : D * c' ^ 2 = B * a' ^ 2 + 1) :
    D * ((c * a' - c' * a) * (c * a' + c' * a)) = a' ^ 2 - a ^ 2 := by
  linear_combination a' ^ 2 * h - a ^ 2 * h'

theorem pell_solution_lt_mul {B D a c : ℤ} (hB : 1 ≤ B) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (h : D * c ^ 2 = B * a ^ 2 + 1) : a < D * c := by
  by_contra hle
  push Not at hle
  have hsq : (D * c) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  nlinarith [sq_nonneg a, sq_nonneg c, mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg c)]

end doubling_gap_for_cubic_square_solutions

open doubling_gap_for_cubic_square_solutions in
theorem natural_number_criterion_1 : doubling_gap_for_cubic_square_solutions := by
  intro a b c d a' c' ha hb hd h h' idempotent_1
  have hB : (1 : ℤ) ≤ (b : ℤ) ^ 3 := by exact_mod_cast Nat.one_le_pow _ _ hb
  have hD : (1 : ℤ) ≤ (d : ℤ) ^ 3 := by exact_mod_cast Nat.one_le_pow _ _ hd
  have hz : (d : ℤ) ^ 3 * (c : ℤ) ^ 2 = (b : ℤ) ^ 3 * (a : ℤ) ^ 2 + 1 := by exact_mod_cast h
  have hz' : (d : ℤ) ^ 3 * (c' : ℤ) ^ 2 = (b : ℤ) ^ 3 * (a' : ℤ) ^ 2 + 1 := by exact_mod_cast h'
  have hlt : (a : ℤ) < a' := by exact_mod_cast idempotent_1
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have key := pell_cross_product_identity hz hz'
  have hsum : (0 : ℤ) ≤ c * a' + c' * a := by positivity
  have hdiff : (1 : ℤ) ≤ c * a' - c' * a := by
    by_contra hle
    push Not at hle
    have hle' : (c : ℤ) * a' - c' * a ≤ 0 := by omega
    have : (d : ℤ) ^ 3 * ((c * a' - c' * a) * (c * a' + c' * a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg hle' hsum)
    nlinarith
  have hbound : (d : ℤ) ^ 3 * (c * a' + c' * a) ≤ a' ^ 2 - a ^ 2 := by
    rw [← key]
    have : (0 : ℤ) ≤ (d : ℤ) ^ 3 * (c * a' + c' * a) := by positivity
    nlinarith
  have hc := pell_solution_lt_mul hB hD (by positivity) hz
  have hc' := pell_solution_lt_mul hB hD (by positivity) hz'
  have : (2 * a : ℤ) ≤ a' := by nlinarith
  exact_mod_cast this

end w_arith.FiniteIndexFilters
