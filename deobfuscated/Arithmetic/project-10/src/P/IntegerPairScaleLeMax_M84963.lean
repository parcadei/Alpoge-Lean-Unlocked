module
public import P.RationalFiberCardBound_M40494

public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1

private theorem integer_pair_scale_le_max (A B : ℤ) :
    integer_pair_scale A B ≤ max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (weierstrass_invariant A B).natAbs :=
  le_max_of_le_left (max_le_max (Nat.le_mul_of_pos_left _ (by norm_num))
    (Nat.le_mul_of_pos_left _ (by norm_num)))

private theorem max_le_integer_pair_scale (A B : ℤ) :
    max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (weierstrass_invariant A B).natAbs ≤
      31 * integer_pair_scale A B := by
  have hA : A.natAbs ^ 3 ≤ integer_pair_scale A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ integer_pair_scale A B := le_max_right _ _
  have hD : (weierstrass_invariant A B).natAbs ≤ 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by
    refine (Int.natAbs_add_le _ _).trans ?_
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

private theorem abs_mul_le_scale_rpow (A B : ℤ) :
    (A.natAbs * B.natAbs : ℝ) ≤ (integer_pair_scale A B : ℝ) ^ ((5 : ℝ) / 6) := by
  have hA : (A.natAbs : ℝ) ^ 3 ≤ integer_pair_scale A B := by exact_mod_cast le_max_left _ _
  have hB : (B.natAbs : ℝ) ^ 2 ≤ integer_pair_scale A B := by exact_mod_cast le_max_right _ _
  have abv_100 : ((integer_pair_scale A B : ℝ) ^ ((5 : ℝ) / 6)) ^ 6 = (integer_pair_scale A B : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  calc (A.natAbs * B.natAbs : ℝ) ^ 6 = ((A.natAbs : ℝ) ^ 3) ^ 2 * ((B.natAbs : ℝ) ^ 2) ^ 3 := by
        ring
    _ ≤ (integer_pair_scale A B : ℝ) ^ 2 * (integer_pair_scale A B : ℝ) ^ 3 := by gcongr
    _ = _ := by rw [abv_100]; ring

theorem finite_sum_computation : finite_enumeration_condition_2 := by
  intro hT hR A B h_loc_10644 hA hB hD
  obtain ⟨-, -, -, hg, -⟩ := hT A B hA hB hD
  have h_loc_1568 := hR A B h_loc_10644 hA hB hD
  set c := (integer_pair_indices A B).1 + (integer_pair_indices A B).2
  have hH : integer_pair_scale A B ≤ c * integer_pair_bound_2 A B := hg ▸ integer_pair_scale_le_max A B
  have h_lt_593 : 0 < integer_pair_bound_2 A B :=
    Nat.gcd_pos_of_pos_left _ (by positivity)
  refine ⟨?_, (Nat.le_mul_of_pos_right c h_lt_593).trans (hg ▸ max_le_integer_pair_scale A B)⟩
  have log_height_nat_cast_le_finrank_mul : naturalRadical_1 ((integer_pair_indices A B).1 * (integer_pair_indices A B).2 * c) * integral_height A B * integer_pair_scale A B ≤
      combined_arithmetic_bound * integer_pair_modulus A B * A.natAbs * B.natAbs * c := by
    refine (Nat.mul_le_mul_left _ hH).trans ?_
    rw [show ∀ x y z w : ℕ, x * y * (z * w) = x * w * y * z by intros; ring]
    exact Nat.mul_le_mul_right _ h_loc_1568
  have hpos : (0 : ℝ) < integer_pair_scale A B := by
    have : 0 < A.natAbs ^ 3 := by positivity
    exact_mod_cast this.trans_le (le_max_left _ _)
  rw [show -(1 : ℝ) / 6 = 5 / 6 - 1 by norm_num, Real.rpow_sub hpos, Real.rpow_one,
    ← mul_div_assoc, le_div_iff₀ hpos]
  calc _ ≤ (combined_arithmetic_bound * integer_pair_modulus A B * A.natAbs * B.natAbs * c : ℝ) := by
        exact_mod_cast log_height_nat_cast_le_finrank_mul
    _ = combined_arithmetic_bound * integer_pair_modulus A B * c * (A.natAbs * B.natAbs : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_mul_le_scale_rpow A B) (by positivity)

end Corollaries_1.PrimeWeights_3
