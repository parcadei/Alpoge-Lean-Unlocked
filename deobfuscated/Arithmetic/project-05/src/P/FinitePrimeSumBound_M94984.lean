module
public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

private theorem three_term_geom_sum_ne_square {x : ℕ} (hx : 0 < x) (y : ℕ) :
    ∑ i ∈ Finset.range 3, x ^ i ≠ y ^ 2 := by
  intro h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hxy : x < y := by nlinarith
  have hyx : y < x + 1 := by nlinarith
  omega

private theorem linear_terms_le_bilinear_bound {n q : ℕ} (hn : 3 ≤ n) (hq : 2 ≤ q) (h : ¬(n = 3 ∧ q = 2)) :
    n * q + (36 * q + 18 * n) ≤ 17 * n * q + 18 := by
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | h_le_4618
  · have hq3 : 3 ≤ q := by omega
    nlinarith
  · nlinarith [Nat.mul_le_mul (Nat.sub_le_sub_right h_le_4618 4) (Nat.sub_le_sub_right hq 2),
      Nat.sub_add_cancel h_le_4618, Nat.sub_add_cancel hq]

theorem finite_prime_sum_bound_1 : prime_density_bound_1 := by
  rintro ⟨hmul, ten_101, hle, -⟩ K hK x y n q hx hy hn hq hS
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : n * q + (36 * q + 18 * n) ≤ 17 * n * q + 18 :=
    linear_terms_le_bilinear_bound hn hq fun h ↦ three_term_geom_sum_ne_square (by omega) y (h.1 ▸ h.2 ▸ hS)
  have hsum : (x - 1) * y ^ q + 1 = x ^ n := by
    rw [← hS]
    zify [(by omega : 1 ≤ x)]
    linear_combination geom_sum_mul (x : ℤ) n
  have habc := hK ((x - 1) * y ^ q) 1 (x ^ n) (Nat.mul_pos (by omega) (by positivity)) one_pos
    (Nat.coprime_one_right _) hsum
  have h_loc_1568 : naturalRadical_1 ((x - 1) * y ^ q * 1 * x ^ n) ≤ x * y * x := by
    rw [mul_one]
    calc naturalRadical_1 ((x - 1) * y ^ q * x ^ n) ≤ naturalRadical_1 ((x - 1) * y ^ q) * naturalRadical_1 (x ^ n) := hmul _ _
      _ ≤ naturalRadical_1 (x - 1) * naturalRadical_1 (y ^ q) * naturalRadical_1 (x ^ n) := Nat.mul_le_mul_right _ (hmul _ _)
      _ = naturalRadical_1 (x - 1) * naturalRadical_1 y * naturalRadical_1 x := by rw [ten_101 y q (by omega), ten_101 x n (by omega)]
      _ ≤ x * y * x := Nat.mul_le_mul (Nat.mul_le_mul ((hle _ (by omega)).trans (by omega))
          (hle y (by omega))) (hle x (by omega))
  set R : ℝ := (naturalRadical_1 ((x - 1) * y ^ q * 1 * x ^ n) : ℝ)
  have hlo_118 : 0 ≤ R := Nat.cast_nonneg _
  have h_loc_14013 : R ≤ (x : ℝ) ^ 2 * y := by
    have : R ≤ ((x * y * x : ℕ) : ℝ) := Nat.cast_le.mpr h_loc_1568
    push_cast at this
    linarith
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hxn : (0 : ℝ) < (x : ℝ) ^ n := by positivity
  push_cast at habc
  have hK0 : 0 < K := by
    by_contra h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (Real.rpow_nonneg hlo_118 (1 + 1 / 17))]
  have h_loc_7572 : ((x : ℝ) ^ n) ^ 17 ≤ K ^ 17 * R ^ 18 := by
    calc ((x : ℝ) ^ n) ^ 17 ≤ (K * R ^ ((1 : ℝ) + 1 / 17)) ^ 17 := pow_le_pow_left₀ hxn.le habc 17
      _ = K ^ 17 * R ^ 18 := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hlo_118]
        norm_num
  have polynomial_descent_of_dehomogenization : (x : ℝ) * (y : ℝ) ^ q ≤ 2 * (x : ℝ) ^ n := by
    have h_mem_1513 : ((x : ℝ) - 1) * (y : ℝ) ^ q + 1 = (x : ℝ) ^ n := by
      have := congrArg (fun m : ℕ ↦ (m : ℝ)) hsum
      push_cast [Nat.cast_sub (by omega : 1 ≤ x)] at this
      exact this
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (by positivity : (0 : ℝ) ≤ (y : ℝ) ^ q)]
  have h_loc_3471 : ((x : ℝ) ^ n) ^ q ≤ 2 ^ 18 * (K ^ 17) ^ q := by
    have hX : (0 : ℝ) < (x : ℝ) ^ (36 * q + 18 * n) := by positivity
    refine le_of_mul_le_mul_right ?_ hX
    calc ((x : ℝ) ^ n) ^ q * (x : ℝ) ^ (36 * q + 18 * n)
        = (x : ℝ) ^ (n * q + (36 * q + 18 * n)) := by rw [← pow_mul, ← pow_add]
      _ ≤ (x : ℝ) ^ (17 * n * q + 18) := pow_le_pow_right₀ hx1 parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ = (((x : ℝ) ^ n) ^ 17) ^ q * (x : ℝ) ^ 18 := by ring
      _ ≤ (K ^ 17 * R ^ 18) ^ q * (x : ℝ) ^ 18 := by gcongr
      _ ≤ (K ^ 17 * ((x : ℝ) ^ 2 * y) ^ 18) ^ q * (x : ℝ) ^ 18 := by gcongr
      _ = (K ^ 17) ^ q * (x : ℝ) ^ (36 * q) * ((x : ℝ) * (y : ℝ) ^ q) ^ 18 := by ring
      _ ≤ (K ^ 17) ^ q * (x : ℝ) ^ (36 * q) * (2 * (x : ℝ) ^ n) ^ 18 := by gcongr
      _ = 2 ^ 18 * (K ^ 17) ^ q * (x : ℝ) ^ (36 * q + 18 * n) := by ring
  have h4 : (2 : ℝ) ^ 18 ≤ (4 ^ 17) ^ q :=
    calc (2 : ℝ) ^ 18 ≤ 4 ^ 17 := by norm_num
      _ ≤ (4 ^ 17) ^ q := le_self_pow₀ (by norm_num) (by omega)
  refine (pow_le_pow_iff_left₀ hxn.le (by positivity) (by omega : q ≠ 0)).mp ?_
  calc ((x : ℝ) ^ n) ^ q ≤ 2 ^ 18 * (K ^ 17) ^ q := h_loc_3471
    _ ≤ (4 ^ 17) ^ q * (K ^ 17) ^ q := by gcongr
    _ = ((4 * K) ^ 17) ^ q := by ring

end Corollaries_1
