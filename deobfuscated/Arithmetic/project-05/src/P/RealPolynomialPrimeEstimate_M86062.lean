module
public import P.NatBoundOfNaturalInequalities_M82168

@[expose] public section

namespace Corollaries_1.PrimeExponentialSum

open AbcStatement_1 Polynomial
open scoped Nat

private lemma twice_power_product_le {b d M k j : ℕ} (hb : b ≤ d + 1)
    (hM : 1 ≤ M) (hk : k ≤ d + 1) (hj : j ≤ d + 1) :
    2 * (b ^ k * M ^ j) ≤ prime_degree_cutoff d M := by
  rw [prime_degree_cutoff, mul_pow]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hb k).trans (Nat.pow_le_pow_right (by omega) hk))
    (Nat.pow_le_pow_right hM hj))

private lemma power_estimate_of_le {e n : ℕ} {K L Z r C F : ℝ} (hK : 0 ≤ K) (hL : 2 ≤ L)
    (int_109 : 1 ≤ Z) (hr₀ : 0 ≤ r) (hr : r ≤ L * Z ^ e) (hC₁ : 1 ≤ C) (hC : C ≤ L)
    (hF₀ : 0 ≤ F) (hF : C * F ≤ Z ^ (e + 2) + r)
    (hB : Z ^ (e + 2) ≤ K * (Z * r * C * 4 ^ n) ^ (1 + 1 / (((2 * e + 3 : ℕ) : ℝ) + 1))) :
    F ≤ (K ^ 2 * L ^ 9) ^ (e + 2) * ((256 : ℝ) ^ (e + 2)) ^ n := by
  have h_le_8020 : 0 < Z := one_pos.trans_le int_109
  have h_le_5730 : 0 ≤ Z * r * C * 4 ^ n := by positivity
  have hX : Z * r * C * 4 ^ n ≤ Z ^ (e + 1) * (L ^ 2 * 4 ^ n) :=
    calc Z * r * C * 4 ^ n ≤ Z * (L * Z ^ e) * L * 4 ^ n := by gcongr
      _ = Z ^ (e + 1) * (L ^ 2 * 4 ^ n) := by ring
  have ten_101 : ((Z * r * C * 4 ^ n) ^ (1 + 1 / (((2 * e + 3 : ℕ) : ℝ) + 1))) ^ (2 * (e + 2)) =
      (Z * r * C * 4 ^ n) ^ (2 * e + 5) := by
    rw [← Real.rpow_mul_natCast h_le_5730, ← Real.rpow_natCast _ (2 * e + 5)]
    congr 1
    push_cast
    field_simp
    ring
  have h₁ := pow_le_pow_left₀ (by positivity) hB (2 * (e + 2))
  rw [mul_pow, ten_101] at h₁
  have h₂ : Z ^ ((e + 1) * (2 * e + 5)) * Z ^ (e + 3) ≤
      Z ^ ((e + 1) * (2 * e + 5)) * (K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5)) :=
    calc Z ^ ((e + 1) * (2 * e + 5)) * Z ^ (e + 3) = (Z ^ (e + 2)) ^ (2 * (e + 2)) := by ring
      _ ≤ K ^ (2 * (e + 2)) * (Z * r * C * 4 ^ n) ^ (2 * e + 5) := h₁
      _ ≤ K ^ (2 * (e + 2)) * (Z ^ (e + 1) * (L ^ 2 * 4 ^ n)) ^ (2 * e + 5) := by gcongr
      _ = _ := by ring
  have h_diff_52 : Z ^ (e + 2) ≤ K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5) :=
    (pow_le_pow_right₀ int_109 (Nat.le_succ _)).trans (le_of_mul_le_mul_left h₂ (by positivity))
  have h_loc_22377 : Z ^ e ≤ Z ^ (e + 2) := pow_le_pow_right₀ int_109 (by omega)
  calc F ≤ C * F := le_mul_of_one_le_left hF₀ hC₁
    _ ≤ Z ^ (e + 2) + L * Z ^ (e + 2) := hF.trans (by gcongr; exact hr.trans (by gcongr))
    _ ≤ L ^ 2 * Z ^ (e + 2) := by
      have := mul_le_mul_of_nonneg_right (show 1 + L ≤ L ^ 2 by nlinarith) (pow_pos h_le_8020 (e + 2)).le
      linarith
    _ ≤ L ^ 2 * (K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5)) := by gcongr
    _ = K ^ (2 * (e + 2)) * L ^ (4 * e + 12) * 4 ^ (n * (2 * e + 5)) := by ring
    _ ≤ K ^ (2 * (e + 2)) * L ^ (9 * e + 18) * 4 ^ (n * (4 * e + 8)) := by
      gcongr <;> linarith
    _ = (K ^ 2 * L ^ 9) ^ (e + 2) * ((256 : ℝ) ^ (e + 2)) ^ n := by
      rw [← pow_mul, show (256 : ℝ) = 4 ^ 4 by norm_num, ← pow_mul]
      ring

theorem real_polynomial_prime_estimate_1 : prime_polynomial_estimate_8 := by
  intro hG hD hV e K hK P M hP hM x n hx
  obtain ⟨com_102, h_loc_9650⟩ := hV P M (by omega) hM x
  rw [hP] at com_102
  rw [hx, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !)] at com_102 h_loc_9650
  refine ⟨?_, h_loc_9650⟩
  have ha : P.coeff (e + 2) ≠ 0 := by
    rw [← hP, coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hP
  have haM : |P.coeff (e + 2)| ≤ M := hM _
  have hM₁ : 1 ≤ M := by exact_mod_cast (Int.one_le_abs ha).trans haM
  obtain ⟨L, hL⟩ : ∃ L, L = prime_degree_cutoff (e + 2) M := ⟨_, rfl⟩
  suffices n ≤ L ∨ n ≤ 3 * 256 ^ (e + 2) + Nat.log 2 ((K ^ 2 * L ^ 9) ^ (e + 2)) by
    rw [prime_bound_by_degree_and_size, ← hL]
    omega
  by_cases h_loc_19113 : |x| ≤ M
  · left
    have h₁ : (n ! : ℤ) ≤ ((e + 3) ^ 1 * M ^ (e + 3) : ℕ) :=
      calc (n ! : ℤ) ≤ (↑(e + 2) + 1) * M * max 1 |x| ^ (e + 2) := com_102
        _ ≤ (↑(e + 2) + 1) * M * M ^ (e + 2) := by
          gcongr
          exact max_le (by exact_mod_cast hM₁) h_loc_19113
        _ = _ := by push_cast; ring
    have h₂ := twice_power_product_le (b := e + 3) (d := e + 2) (k := 1)
      (j := e + 3) le_rfl hM₁ (by omega) le_rfl
    have h₃ : n ! ≤ (e + 3) ^ 1 * M ^ (e + 3) := by exact_mod_cast h₁
    have := Nat.self_le_factorial n
    omega
  rw [not_le] at h_loc_19113
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at h_loc_19113
    omega
  obtain ⟨c, h_arg_3144⟩ : ∃ c : ℤ, c = ((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) :=
    ⟨_, rfl⟩
  obtain ⟨z, h_arg_4264⟩ : ∃ z : ℤ, z = ((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1) :=
    ⟨_, rfl⟩
  have hc : c ≠ 0 := by
    rw [h_arg_3144]
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ ha)
  have extension_size_le : 2 * c.natAbs ≤ L := by
    have : (P.coeff (e + 2)).natAbs ≤ M := by
      have : ((P.coeff (e + 2)).natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact haM
      exact_mod_cast this
    rw [hL, h_arg_3144, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _))).trans
      (twice_power_product_le (by omega) hM₁ (by omega) (by omega))
  have hsum : z ^ (e + 2) + (c * (n ! : ℤ) - z ^ (e + 2)) = c * (n ! : ℤ) := by ring
  by_cases hr : c * (n ! : ℤ) - z ^ (e + 2) = 0
  · left
    have := prime_nat_criterion c z (e + 2) n (by omega) hc (by linarith)
    omega
  right
  have hR : |c * (n ! : ℤ) - z ^ (e + 2)| ≤ L * |x| ^ e := by
    have := hD P e M hP hM x hx₀
    rwa [hx, ← h_arg_3144, ← h_arg_4264, ← hL] at this
  have hxz : |x| ≤ |z| := by
    have h₁ : 1 ≤ |P.coeff (e + 2)| := Int.one_le_abs ha
    have h₂ : |P.coeff (e + 1)| ≤ M := hM _
    have h₃ : (2 : ℤ) * |x| ≤ ((e + 2 : ℕ) : ℤ) * |P.coeff (e + 2)| * |x| := by
      gcongr
      push_cast
      nlinarith
    have h₄ := abs_sub_abs_le_abs_sub (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x) (-P.coeff (e + 1))
    rw [sub_neg_eq_add, abs_neg, ← h_arg_4264, abs_mul, abs_mul, Nat.abs_cast] at h₄
    linarith
  have hz : z ≠ 0 := by
    rintro rfl
    exact hx₀ (abs_nonpos_iff.mp (hxz.trans_eq abs_zero))
  have hF : |c| * (n ! : ℤ) ≤ |z| ^ (e + 2) + |c * (n ! : ℤ) - z ^ (e + 2)| := by
    rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !), ← abs_mul, ← hsum, ← abs_pow,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !)]
    exact abs_add_le _ _
  have h_loc_3004 : |c| ≤ L := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (by omega : c.natAbs ≤ L)
  have hL₂ : 2 ≤ L := by
    simpa [hL] using twice_power_product_le (b := 1) (d := e + 2) (k := 0)
      (j := 0) (by omega) hM₁ (by omega) (by omega)
  have hB := hK z _ c (e + 2) n (by omega) hz hr hc hsum
  have key := power_estimate_of_le (F := (n ! : ℝ)) (L := (L : ℝ)) (by positivity)
    (by exact_mod_cast hL₂) (by exact_mod_cast Int.one_le_abs hz) (abs_nonneg _)
    (by exact_mod_cast hR.trans (by gcongr)) (by exact_mod_cast Int.one_le_abs hc)
    (by exact_mod_cast h_loc_3004) (by positivity) (by exact_mod_cast hF) hB
  have log_height_nat_cast_le_finrank_mul : n ! ≤ (K ^ 2 * L ^ 9) ^ (e + 2) * (256 ^ (e + 2)) ^ n := by exact_mod_cast key
  exact hG n _ _ (Nat.one_le_pow _ _ (by norm_num)) log_height_nat_cast_le_finrank_mul

end Corollaries_1.PrimeExponentialSum
