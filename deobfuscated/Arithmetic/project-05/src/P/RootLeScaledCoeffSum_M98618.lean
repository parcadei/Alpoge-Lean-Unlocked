module
public import P.ComputableCardinalityBound_M46566

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1

namespace fermat_exponent_cutoff

theorem radical_le_self {m : ℕ} (hm : m ≠ 0) : naturalRadical_1 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by unfold naturalRadical_1; exact Nat.prod_primeFactors_dvd m)

theorem radical_pow_1 (m : ℕ) {N : ℕ} (hN : N ≠ 0) : naturalRadical_1 (m ^ N) = naturalRadical_1 m := by
  unfold naturalRadical_1
  rw [Nat.primeFactors_pow m hN]

theorem root_le_scaled_coeff_sum {x z N : ℕ} (hN : N ≠ 0) (h : x ^ N ≤ z ^ N) : x ≤ z :=
  (Nat.pow_le_pow_iff_left hN).1 h

theorem fermat_rhs_ge_two {N X Y Z : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : X ^ N + Y ^ N = Z ^ N) : 2 ≤ Z := by
  by_contra int_109
  have map_zeta_ratio : Z ^ N ≤ 1 := pow_le_one₀ (Nat.zero_le Z) (by omega)
  have hX1 : 1 ≤ X ^ N := Nat.one_le_pow _ _ hX
  have h_le_6454 : 1 ≤ Y ^ N := Nat.one_le_pow _ _ hY
  omega

theorem exponent_lt_of_power_bound {k N Z : ℕ} (int_109 : 2 ≤ Z) (h : Z ^ N ≤ k * Z ^ 6) : N < k + 7 := by
  by_contra hN
  replace hN : k + 7 ≤ N := Nat.le_of_not_lt hN
  have h_lt_1105 : 0 < Z ^ 6 := by positivity
  have hsplit : Z ^ N = Z ^ (N - 6) * Z ^ 6 := by
    rw [← pow_add]; congr 1; omega
  have h1 : Z ^ (N - 6) ≤ k := by
    rw [hsplit] at h
    exact Nat.le_of_mul_le_mul_right h h_lt_1105
  have h2 : 2 ^ (N - 6) ≤ Z ^ (N - 6) := Nat.pow_le_pow_left int_109 _
  have h3 : 2 ^ (k + 1) ≤ 2 ^ (N - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : k < 2 ^ k := Nat.lt_two_pow_self
  have h5 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end fermat_exponent_cutoff

open fermat_exponent_cutoff in
theorem fermat_exponent_cutoff_exists : fermat_exponent_cutoff := by
  intro K hK N X Y Z hX hY hXY hsum hN
  have lie_103 : N ≠ 0 := by omega
  have hZ2 : 2 ≤ Z := fermat_rhs_ge_two hX hY hsum
  have hXZ : X ≤ Z := root_le_scaled_coeff_sum lie_103 (by omega)
  have h_loc_1991 : Y ≤ Z := root_le_scaled_coeff_sum lie_103 (by omega)
  have h := hK 0 (X ^ N) (Y ^ N) (Z ^ N) (by positivity) (by positivity)
    (Nat.Coprime.pow N N hXY) hsum
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, Real.rpow_natCast] at h
  have h_loc_1568 : naturalRadical_1 (X ^ N * Y ^ N * Z ^ N) ≤ Z ^ 3 := by
    rw [← mul_pow, ← mul_pow, radical_pow_1 _ lie_103]
    calc naturalRadical_1 (X * Y * Z) ≤ X * Y * Z := radical_le_self (by positivity)
      _ ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hXZ h_loc_1991) le_rfl
      _ = Z ^ 3 := by ring
  have log_height_nat_cast_le_finrank_mul : Z ^ N ≤ K 0 * naturalRadical_1 (X ^ N * Y ^ N * Z ^ N) ^ 2 := by exact_mod_cast h
  have hbound : Z ^ N ≤ K 0 * Z ^ 6 := by
    calc Z ^ N ≤ K 0 * naturalRadical_1 (X ^ N * Y ^ N * Z ^ N) ^ 2 := log_height_nat_cast_le_finrank_mul
      _ ≤ K 0 * (Z ^ 3) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h_loc_1568 2)
      _ = K 0 * Z ^ 6 := by ring
  have := exponent_lt_of_power_bound hZ2 hbound
  omega

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
