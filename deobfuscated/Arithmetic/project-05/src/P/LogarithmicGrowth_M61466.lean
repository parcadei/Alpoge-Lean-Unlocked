module
public import P.PolynomialLogBound_M17103

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

namespace logarithmic_growth_condition_1

theorem one_le_natural_radical_1 (m : ℕ) : (1 : ℝ) ≤ (AbcStatement_1.naturalRadical_1 m : ℝ) := by
  have h : 0 < AbcStatement_1.naturalRadical_1 m := Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  exact_mod_cast h

theorem one_le_max_abs_of_ne_zero {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have h' : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast h
  exact le_max_of_le_right h'

theorem degree_sub_one_sub_reciprocal_nonpos {d : ℕ} (hd : d ≤ 1) (n : ℕ) : (d : ℝ) - 1 - 1 / ((n : ℝ) + 1) ≤ 0 := by
  have h1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

end logarithmic_growth_condition_1

open logarithmic_growth_condition_1 in
theorem logarithmic_growth : logarithmic_growth_condition_1 := by
  intro f hd n a b eva_108
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp eva_108).1
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_max_abs_of_ne_zero hb) (degree_sub_one_sub_reciprocal_nonpos hd n)
    _ ≤ _ := one_le_natural_radical_1 _

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
