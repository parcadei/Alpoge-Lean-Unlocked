module
public import P.IteratedComputableBound_M93280

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters

namespace effective_power_bound

private lemma compatible_with_subfield_one (k : ℕ) : compatible_with_subfield k 1 :=
  ⟨Nat.one_pos, fun _ hl hdvd => absurd hdvd hl.not_dvd_one⟩

private lemma shifted_pair_rpow_le {K : ℝ} (hK : polynomial_estimate_condition (1 / 10) K) {n : ℕ}
    (hn : compatible_with_subfield 3 n) (hn2 : compatible_with_subfield 3 (n + 2)) :
    ((n : ℝ) + 2) ^ (767 / 3000 : ℝ) ≤ K * 2 ^ (21 / 10 : ℝ) := by
  have hpos : (n : ℤ) ≠ 0 := by exact_mod_cast hn.1.ne'
  have h_lt_64 : ((n + 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have h := hK 1 (-1) 2 ((n + 2 : ℕ) : ℤ) (n : ℤ) 1 3 3 100 (by norm_num) (by norm_num)
    (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h_lt_64) hpos) one_ne_zero)
    (by simp) (by rw [Int.natAbs_natCast]; exact hn2) (by simpa using hn) (by simpa using compatible_with_subfield_one 100)
    (by push_cast; ring)
  have hM : (n : ℝ) + 2 ≤ max |((1 : ℤ) : ℝ) * (((n + 2 : ℕ) : ℤ) : ℝ)|
      (max |((-1 : ℤ) : ℝ) * ((n : ℤ) : ℝ)| |((2 : ℤ) : ℝ) * ((1 : ℤ) : ℝ)|) := by
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    push_cast
    rw [one_mul, abs_of_nonneg (by positivity)]
  have hα : (1 - (1 + 1 / 10) * ((1 : ℝ) / (3 : ℕ) + 1 / (3 : ℕ) + 1 / (100 : ℕ))) =
      767 / 3000 := by norm_num
  have hC : |((1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ((2 : ℤ) : ℝ)| ^ (2 + 1 / 10 : ℝ) =
      2 ^ (21 / 10 : ℝ) := by norm_num
  rw [hα, hC] at h
  exact le_trans (Real.rpow_le_rpow (by positivity) hM (by norm_num)) h

private lemma two_rpow_tenth_le : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 5 / 4 := by
  have hlo_156 : ((2 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)
  rw [hlo_156] at this
  norm_num at this

private lemma two_rpow_twenty_one_tenths_le : (2 : ℝ) ^ (21 / 10 : ℝ) ≤ 5 := by
  have hsplit : (2 : ℝ) ^ (21 / 10 : ℝ) = 2 ^ (2 : ℝ) * 2 ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rw [hsplit, Real.rpow_two]
  nlinarith [two_rpow_tenth_le]

end effective_power_bound

open effective_power_bound in
theorem effective_power_bound_holds : effective_power_bound := by
  intro K hK n hn hn2
  have h0 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h := le_trans (shifted_pair_rpow_le hK hn hn2)
    (mul_le_mul_of_nonneg_left two_rpow_twenty_one_tenths_le hK0)
  have bounded_field_representation_one : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (767 / 3000 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have h5 : (1 : ℝ) ≤ 5 * (K : ℝ) := by linarith
  have h1 : (n : ℝ) + 2 ≤ (5 * (K : ℝ)) ^ (4 : ℕ) := by
    calc (n : ℝ) + 2 = (((n : ℝ) + 2) ^ (767 / 3000 : ℝ)) ^ ((767 / 3000 : ℝ)⁻¹) :=
          (Real.rpow_rpow_inv h0 (by norm_num)).symm
      _ ≤ (5 * (K : ℝ)) ^ ((767 / 3000 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (h.trans_eq (mul_comm _ _)) (by norm_num)
      _ ≤ (5 * (K : ℝ)) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h5 (by norm_num)
      _ = (5 * (K : ℝ)) ^ (4 : ℕ) := by norm_cast
  have h2 : (n : ℝ) ≤ (((5 * K) ^ 4 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h2

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
