module
public import P.ArithmeticProjectorCondition_M22359

public section

namespace Corollaries_1

open AbcStatement_1 Real

private lemma prod_factorization_succ_eq_card_divisors (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (n.factorization p + 1) = n.divisors.card :=
  (Nat.card_divisors hn).symm

private lemma seventh_power_root_bound {C N : ℝ} (hC : 1 ≤ C) (hN : 0 ≤ N) (m : ℕ) :
    (C * N ^ (7 : ℝ)) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C * N ^ (1 / ((m : ℝ) + 1)) := by
  have hk : (0 : ℝ) < ((7 * m + 7 : ℕ) : ℝ) := by positivity
  have polynomial_data_11 : 0 ≤ N ^ (7 : ℝ) := rpow_nonneg hN _
  rw [mul_rpow (by linarith) polynomial_data_11, ← rpow_mul hN]
  have he : (7 : ℝ) * (1 / ((7 * m + 7 : ℕ) : ℝ)) = 1 / ((m : ℝ) + 1) := by
    push_cast
    field_simp
  rw [he]
  gcongr
  calc C ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C ^ (1 : ℝ) := by
        apply rpow_le_rpow_of_exponent_le hC
        rw [div_le_one hk]
        exact_mod_cast (by omega : 1 ≤ 7 * m + 7)
    _ = C := rpow_one C

theorem number_field_real_integer_bound : discriminant_divisor_bound_reduction := by
  intro hD h_loc_8050 K hK m W hΔ stable_subspace_of_commuting_span
  set D := W.Δ.natAbs with h_arg_1973
  have hD0 : D ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [prod_factorization_succ_eq_card_divisors D hD0]
  set N : ℝ := (weierstrass_conductor_1 W : ℝ) with h_loc_22791
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set G : ℝ := (szpiro_bound_of_unary_function K 0 : ℝ) with h_loc_7129
  have hG : 1 ≤ G := by
    simp only [h_loc_7129, szpiro_bound_of_unary_function]
    have : 1 ≤ 6 ^ 12 * 36 ^ 7 * max (K (szpiroIndex_1 0)) 1 ^ 7 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h_loc_18029 := h_loc_8050 K hK 0 W hΔ stable_subspace_of_commuting_span
  have h7 : (6 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = 7 := by norm_num
  rw [h7] at h_loc_18029
  have h_le_3096 : (D : ℝ) ≤ G * N ^ (7 : ℝ) := by
    refine le_trans ?_ h_loc_18029
    have habs : (D : ℝ) = ((|W.Δ| : ℤ) : ℝ) := by
      rw [h_arg_1973, Nat.cast_natAbs]
    rw [habs]
    exact_mod_cast le_max_right _ _
  have hcard := hD (7 * m + 7) D (by omega)
  have scaled_root_bound : (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ G * N ^ (1 / ((m : ℝ) + 1)) :=
    le_trans (rpow_le_rpow (Nat.cast_nonneg _) h_le_3096 (by positivity))
      (seventh_power_root_bound hG hN m)
  have hconst : (final_growth_bound K m : ℝ) =
      ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * G := by
    simp only [final_growth_bound, h_loc_7129]
    rw [show 14 * m + 14 = 2 * (7 * m + 7) by ring]
    push_cast
    ring
  rw [hconst, mul_assoc]
  calc (D.divisors.card : ℝ)
      ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) :=
        hcard
    _ ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (G * N ^ (1 / ((m : ℝ) + 1))) := by
        gcongr

end Corollaries_1
