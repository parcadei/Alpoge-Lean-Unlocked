module

public import P.RationalFiberCardBound_M40494

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

private theorem nat_abs_pair_sign_cases {u v : ℤ} (hu : u ≠ 0) (wed_100 : 0 < v) (hw : u + v ≠ 0)
    (huv : IsCoprime u v) {p : ℕ × ℕ}
    (hp : p = if 0 < u then (u.natAbs, v.natAbs)
      else if 0 < u + v then ((u + v).natAbs, u.natAbs) else (v.natAbs, (u + v).natAbs)) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      ((p.1 : ℤ) + p.2) = max (max |u| v) |u + v| ∧
      (p.1 : ℤ) * p.2 * (p.1 + p.2) = |u| * v * |u + v| := by
  obtain ⟨a, b, hab⟩ := huv
  split_ifs at hp with h₁ h₂ <;> subst hp
  · refine ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp ⟨a, b, hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_pos h₁, abs_of_pos wed_100,
        abs_of_pos (by omega : 0 < u + v)]
    omega
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b, a - b, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos h₂]
    · omega
    · ring
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b - a, a, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos wed_100,
        abs_of_neg (by omega : u + v < 0)]
    · omega
    · ring

theorem finite_computation_identity : effective_count_condition_1 := by
  intro A B hA hB hD
  have h4 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have h_loc_8971 : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hg : 0 < integer_pair_bound_2 A B := Nat.gcd_pos_of_pos_left _ (by positivity)
  have h_ne_zero_105 : (0 : ℤ) < integer_pair_bound_2 A B := by exact_mod_cast hg
  have h_le_1245 : (integer_pair_bound_2 A B : ℤ) ∣ 4 * A ^ 3 := Int.natCast_dvd.mpr (h4 ▸ Nat.gcd_dvd_left _ _)
  have h_loc_15222 : (integer_pair_bound_2 A B : ℤ) ∣ 27 * B ^ 2 := Int.natCast_dvd.mpr (h_loc_8971 ▸ Nat.gcd_dvd_right _ _)
  have hu : left_integer_parameter A B * integer_pair_bound_2 A B = 4 * A ^ 3 := Int.ediv_mul_cancel h_le_1245
  have wed_100 : right_integer_parameter A B * integer_pair_bound_2 A B = 27 * B ^ 2 := Int.ediv_mul_cancel h_loc_15222
  have hw : (left_integer_parameter A B + right_integer_parameter A B) * integer_pair_bound_2 A B = weierstrass_invariant A B := by
    rw [add_mul, hu, wed_100, weierstrass_invariant]
  have hcop : IsCoprime (left_integer_parameter A B) (right_integer_parameter A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, left_integer_parameter, right_integer_parameter, Int.gcd_div h_le_1245 h_loc_15222, Int.gcd, h4, h_loc_8971,
      Int.natAbs_natCast]
    exact Nat.div_self hg
  have submodule_independence : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (pow_ne_zero 2 hB).symm
  have h_lt_791 : 0 < right_integer_parameter A B := by nlinarith
  have hu0 : left_integer_parameter A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hu
    exact hA (by simpa using hu.symm)
  have hw0 : left_integer_parameter A B + right_integer_parameter A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hw
    exact hD hw.symm
  obtain ⟨ha, hb, hab, hsum, height_bound_prod⟩ := nat_abs_pair_sign_cases (p := integer_pair_indices A B) hu0 h_lt_791 hw0 hcop rfl
  have map_partial_sum : |left_integer_parameter A B| * integer_pair_bound_2 A B = 4 * |A| ^ 3 := by
    rw [← abs_of_pos h_ne_zero_105, ← abs_mul, hu, abs_mul, abs_pow]
    norm_num
  have ev : right_integer_parameter A B * integer_pair_bound_2 A B = 27 * |B| ^ 2 := by rw [wed_100, sq_abs]
  have weighted_idempotent_presentation : |left_integer_parameter A B + right_integer_parameter A B| * integer_pair_bound_2 A B = |weierstrass_invariant A B| := by
    rw [← abs_of_pos h_ne_zero_105, ← abs_mul, hw]
  refine ⟨ha, hb, hab, ?_, ?_⟩ <;> rw [← Nat.cast_inj (R := ℤ)] <;> push_cast
  · rw [hsum, max_mul_of_nonneg _ _ h_ne_zero_105.le, max_mul_of_nonneg _ _ h_ne_zero_105.le, map_partial_sum, ev, weighted_idempotent_presentation]
  · calc _ = (|left_integer_parameter A B| * integer_pair_bound_2 A B) * (right_integer_parameter A B * integer_pair_bound_2 A B) *
          (|left_integer_parameter A B + right_integer_parameter A B| * integer_pair_bound_2 A B) := by rw [height_bound_prod]; ring
      _ = _ := by rw [map_partial_sum, ev, weighted_idempotent_presentation]

end Corollaries_1.PrimeWeights_3
