module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace Corollaries_1

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace weierstrass_dedekind_criterion

namespace PrimeMatrixArithmetic

variable {p : ℕ} [Fact p.Prime]


private def prime_matrix_bound_7 (m : ℕ) : ℕ := 2 ^ m

private theorem two_pow_le_matrix_bound {k m : ℕ} (h : k ≤ m) : (2 : ℕ) ^ k ≤ prime_matrix_bound_7 m :=
  Nat.pow_le_pow_right (by norm_num) h

omit [Fact p.Prime] in
theorem large_prime_log_lower_bound (hp : weierstrass_degree_bound_1 ≤ p) : (10 : ℝ) ^ 11 ≤ Real.log p := by
  have h : (2 : ℕ) ^ (2 ^ 40) ≤ prime_matrix_bound_7 (2 ^ 160) := two_pow_le_matrix_bound (by norm_num)
  have h' : (((2 : ℕ) ^ (2 ^ 40) : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr (h.trans hp)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h'
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hl
  have h2 := Real.log_two_gt_d9
  push_cast at hl
  clear h h' hp
  norm_num at hl ⊢
  linarith

omit [Fact p.Prime] in
theorem ten_thousand_le_of_degree_bound (hp : weierstrass_degree_bound_1 ≤ p) : 10 ^ 4 ≤ p := by
  have h : (2 : ℕ) ^ 14 ≤ prime_matrix_bound_7 (2 ^ 160) := two_pow_le_matrix_bound (by norm_num)
  have h' : (2 : ℕ) ^ 14 ≤ p := h.trans hp
  calc 10 ^ 4 ≤ (2 : ℕ) ^ 14 := by norm_num
    _ ≤ p := h'

omit [Fact p.Prime] in
private theorem prime_exp_log_and_log_bound (hp : weierstrass_degree_bound_1 ≤ p) :
    (p : ℝ) = Real.exp (Real.log p) ∧ (10 : ℝ) ^ 11 ≤ Real.log p := by
  refine ⟨(Real.exp_log ?_).symm, large_prime_log_lower_bound hp⟩
  have := ten_thousand_le_of_degree_bound hp
  positivity

private theorem half_sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have := Real.pow_div_factorial_le_exp x hx 2
  norm_num [Nat.factorial] at this
  linarith

omit [Fact p.Prime] in
private theorem exp_mul_log_prime_powers (hp : weierstrass_degree_bound_1 ≤ p) :
    (10 : ℝ) ^ 11 ≤ Real.log p ∧ (10 : ℝ) ^ 11 ≤ p ∧ 200 * Real.log p ≤ p ∧
      Real.exp (5 * Real.log p) = (p : ℝ) ^ 5 ∧ Real.exp (6 * Real.log p) = (p : ℝ) ^ 6 := by
  obtain ⟨hpe, hL⟩ := prime_exp_log_and_log_bound hp
  clear hp
  have hsq := half_sq_le_exp (le_trans (by norm_num) hL : (0 : ℝ) ≤ Real.log p)
  rw [← hpe] at hsq
  have h1 := Real.add_one_le_exp (Real.log p)
  rw [← hpe] at h1
  refine ⟨hL, by linarith, by nlinarith, ?_, ?_⟩
  · rw [show 5 * Real.log p = Real.log p + Real.log p + Real.log p + Real.log p + Real.log p by ring]
    simp only [Real.exp_add]
    rw [← hpe]
    ring
  · rw [show 6 * Real.log p = Real.log p + Real.log p + Real.log p + Real.log p + Real.log p + Real.log p by ring]
    simp only [Real.exp_add]
    rw [← hpe]
    ring

omit [Fact p.Prime] in
theorem gaussian_tail_ratio_le_tenth (hp : weierstrass_degree_bound_1 ≤ p) {y : ℝ} (hy : 1 ≤ y) :
    48 ^ 3 * (Real.exp (-(π * y * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * y / p)) / 4))
      ≤ 1 / 10 := by
  obtain ⟨hL, hP, hPL, h5, -⟩ := exp_mul_log_prime_powers hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  have hP0 : 0 < P := by linarith
  have hpi := Real.pi_gt_three
  have hc : P / 100 ≤ P / 96 - 200 / P := by
    have : 200 / P ≤ P / 2400 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      nlinarith
    linarith
  have hlo_102 : -(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P) = -(π * y * (P / 96 - 200 / P)) := by
    field_simp
    ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : -(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P) ≤ -(5 * L) := by
    rw [hlo_102, neg_le_neg_iff]
    have h0 : 0 ≤ P / 100 := by positivity
    have : 3 * 1 * (P / 100) ≤ π * y * (P / 96 - 200 / P) := by
      exact mul_le_mul (by nlinarith) hc h0 (by positivity)
    linarith
  have hrw : Real.exp (-(π * y * (P ^ 2 / 2) / (48 * P))) * (40 * P) ^ 2 / (Real.exp (-(200 * π * y / P)) / 4) =
      6400 * P ^ 2 * Real.exp (-(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P)) := by
    rw [Real.exp_sub]
    field_simp
    ring
  rw [hrw]
  have hE : Real.exp (-(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P)) ≤ 1 / P ^ 5 := by
    calc _ ≤ Real.exp (-(5 * L)) := Real.exp_le_exp.mpr parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ = 1 / P ^ 5 := by rw [Real.exp_neg, h5, one_div]
  have h_loc_4302 : (10 : ℝ) ^ 33 ≤ P ^ 3 := by
    calc (10 : ℝ) ^ 33 = ((10 : ℝ) ^ 11) ^ 3 := by norm_num
      _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP 3
  calc 48 ^ 3 * (6400 * P ^ 2 * Real.exp _) ≤ 48 ^ 3 * (6400 * P ^ 2 * (1 / P ^ 5)) := by gcongr
    _ = 48 ^ 3 * 6400 / P ^ 3 := by field_simp
    _ ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

omit [Fact p.Prime] in
theorem exponential_error_le_tenth (hp : weierstrass_degree_bound_1 ≤ p) {y : ℝ} (hy : Real.log p ^ 20 ≤ y) :
    4 * p * (48 ^ 3 * (Real.exp (-(π * y * p / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * y / p)) / 4)))
      ≤ 1 / 10 := by
  obtain ⟨hL, hP, hPL, -, abv_100⟩ := exp_mul_log_prime_powers hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  have hP0 : 0 < P := by linarith
  have hpi := Real.pi_gt_three
  have coefficient_norm_4 : 1 ≤ L := le_trans (by norm_num) hL
  have h_le_897 : L ≤ L ^ 19 := le_self_pow₀ coefficient_norm_4 (by norm_num)
  have h_le_6729 : L * L ≤ L ^ 20 := by
    calc L * L ≤ L * L ^ 19 := mul_le_mul_of_nonneg_left h_le_897 (by linarith)
      _ = L ^ 20 := by ring
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have hc : 1 / 96 ≤ 1 / 48 - 200 / P := by
    have : 200 / P ≤ 1 / 96 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      nlinarith
    linarith
  have hlo_102 : -(π * y * P / (48 * P)) - -(200 * π * y / P) = -(π * y * (1 / 48 - 200 / P)) := by
    field_simp
    ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : -(π * y * P / (48 * P)) - -(200 * π * y / P) ≤ -(6 * L) := by
    rw [hlo_102, neg_le_neg_iff]
    have : 3 * y * (1 / 96) ≤ π * y * (1 / 48 - 200 / P) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpi.le hy0) hc (by norm_num) (by positivity)
    nlinarith
  have hrw : Real.exp (-(π * y * P / (48 * P))) * (40 * P) ^ 2 / (Real.exp (-(200 * π * y / P)) / 4) =
      6400 * P ^ 2 * Real.exp (-(π * y * P / (48 * P)) - -(200 * π * y / P)) := by
    rw [Real.exp_sub]
    field_simp
    ring
  rw [hrw]
  have hE : Real.exp (-(π * y * P / (48 * P)) - -(200 * π * y / P)) ≤ 1 / P ^ 6 := by
    calc _ ≤ Real.exp (-(6 * L)) := Real.exp_le_exp.mpr parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ = 1 / P ^ 6 := by rw [Real.exp_neg, abv_100, one_div]
  have h_loc_4302 : (10 : ℝ) ^ 33 ≤ P ^ 3 := by
    calc (10 : ℝ) ^ 33 = ((10 : ℝ) ^ 11) ^ 3 := by norm_num
      _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP 3
  calc 4 * P * (48 ^ 3 * (6400 * P ^ 2 * Real.exp _)) ≤ 4 * P * (48 ^ 3 * (6400 * P ^ 2 * (1 / P ^ 6))) := by
        gcongr
    _ = 4 * 48 ^ 3 * 6400 / P ^ 3 := by field_simp
    _ ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

omit [Fact p.Prime] in
private theorem exp_twentieth_log_prime_bounds (hp : weierstrass_degree_bound_1 ≤ p) :
    Real.exp (Real.log p / 20) ^ 20 = p ∧ Real.exp (Real.log p / 20) ^ 10 = √p ∧
      (10 : ℝ) ^ 9 ≤ Real.exp (Real.log p / 20) := by
  obtain ⟨hpe, hL⟩ := prime_exp_log_and_log_bound hp
  clear hp
  have h_le_6587 : Real.exp (Real.log p / 20) ^ 20 = p := by
    rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * (Real.log p / 20) = Real.log p by push_cast; ring]
    exact hpe.symm
  refine ⟨h_le_6587, ?_, ?_⟩
  · rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (Real.log p / 20) = Real.log p / 2 by push_cast; ring,
      Real.exp_half, ← hpe]
  · have := Real.add_one_le_exp (Real.log p / 20)
    linarith

omit [Fact p.Prime] in
theorem residue_norm_error_le_tenth (hp : weierstrass_degree_bound_1 ≤ p) {y : ℝ} (hy : (p : ℝ) ^ (9 / 10 : ℝ) < y) :
    48 ^ 3 * (4 * p * (48 ^ 2 * (10 ^ 4 * (1 + √(p / y)) ^ 2 / p))) * √(48 ^ 2 * (10 ^ 4 * (1 + √(p / y)) ^ 2 / p))
      ≤ 1 / 10 := by
  obtain ⟨hpe, hL⟩ := prime_exp_log_and_log_bound hp
  obtain ⟨h_ne_zero_132, h_ne_zero_646, hq⟩ := exp_twentieth_log_prime_bounds hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  set q := Real.exp (L / 20)
  have tan_101 : 0 < q := Real.exp_pos _
  have hP0 : 0 < P := by rw [hpe]; exact Real.exp_pos _
  have h_loc_102 : P ^ (9 / 10 : ℝ) = q ^ 18 := by
    rw [Real.rpow_def_of_pos hP0, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h_loc_102] at hy
  have hy0 : 0 < y := lt_trans (by positivity) hy
  set r := √(P / y)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r < q := by
    rw [Real.sqrt_lt' tan_101, div_lt_iff₀ hy0, ← h_ne_zero_132]
    have : q ^ 2 * q ^ 18 < q ^ 2 * y := mul_lt_mul_of_pos_left hy (by positivity)
    calc q ^ 20 = q ^ 2 * q ^ 18 := by ring
      _ < _ := this
  have hsq : √(48 ^ 2 * (10 ^ 4 * (1 + r) ^ 2 / P)) = 4800 * (1 + r) / q ^ 10 := by
    rw [show 48 ^ 2 * (10 ^ 4 * (1 + r) ^ 2 / P) = (4800 * (1 + r) / q ^ 10) ^ 2 by
      rw [← h_ne_zero_132]
      field_simp
      ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  have tangent_size_one_of_height_axioms : 1 ≤ q := le_trans (by norm_num) hq
  have h1r : 1 + r ≤ 2 * q := by linarith
  calc 48 ^ 3 * (4 * P * (48 ^ 2 * (10 ^ 4 * (1 + r) ^ 2 / P))) * (4800 * (1 + r) / q ^ 10)
        = 48 ^ 5 * 4 * 10 ^ 4 * 4800 * (1 + r) ^ 3 / q ^ 10 := by
          field_simp
    _ ≤ 48 ^ 5 * 4 * 10 ^ 4 * 4800 * (2 * q) ^ 3 / q ^ 10 := by gcongr
    _ = 48 ^ 5 * 4 * 10 ^ 4 * 4800 * 8 / q ^ 7 := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          ring
    _ ≤ 1 / 10 := by
      have : ((10 : ℝ) ^ 9) ^ 7 ≤ q ^ 7 := pow_le_pow_left₀ (by norm_num) hq 7
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

private theorem one_add_sq_le_four_mul_sq {r : ℝ} (h : 1 ≤ r) : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith

private theorem sqrt_ratio_le_inv_log_pow {P y L : ℝ} (hP0 : 0 < P) (hy0 : 0 < y) (coefficient_norm_4 : 1 ≤ L) (hy : L ^ 20 ≤ y)
    (hr1 : 1 ≤ √(P / y)) : √(48 ^ 2 * (10 ^ 4 * (1 + √(P / y)) ^ 2 / P)) ≤ 9600 / L ^ 10 := by
  have h_lt_325 : 0 < L := by linarith
  rw [show 9600 / L ^ 10 = √((9600 / L ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have h1 : (1 + √(P / y)) ^ 2 ≤ 4 * (P / y) := by
    rw [← Real.sq_sqrt (div_nonneg hP0.le hy0.le), Real.sqrt_sq (Real.sqrt_nonneg _)]
    exact one_add_sq_le_four_mul_sq hr1
  have h2 : 1 / y ≤ 1 / L ^ 20 := one_div_le_one_div_of_le (by positivity) hy
  calc 48 ^ 2 * (10 ^ 4 * (1 + √(P / y)) ^ 2 / P) ≤ 48 ^ 2 * (10 ^ 4 * (4 * (P / y)) / P) := by gcongr
    _ = 9600 ^ 2 * (1 / y) := by field_simp; ring
    _ ≤ 9600 ^ 2 * (1 / L ^ 20) := by gcongr
    _ = (9600 / L ^ 10) ^ 2 := by field_simp

private theorem logarithmic_tail_estimate {P A B L : ℝ} (hP1 : 1 ≤ P) (coefficient_norm_4 : 1 ≤ L) (h_ne_zero_861 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hAB : A * B ≤ 100 * L ^ 2 * P) (hle_124 : 0 ≤ Real.log A) (exh_100 : Real.log A ≤ 3 / 2 * L - 1) :
    (4 * P * (2 * P ^ 2 / P ^ 9) + (4 * P + 4 * (10 ^ 5 * (1 + A * B / P) * (A * B) * (1 + Real.log A) ^ 2))) / P
      ≤ 17 * 10 ^ 9 * L ^ 6 := by
  have hP0 : 0 < P := by linarith
  have e1 : (4 * P * (2 * P ^ 2 / P ^ 9) + (4 * P + 4 * (10 ^ 5 * (1 + A * B / P) * (A * B) * (1 + Real.log A) ^ 2))) / P
      = 8 / P ^ 7 + 4 + 4 * 10 ^ 5 * (1 + A * B / P) * (A * B / P) * (1 + Real.log A) ^ 2 := by
    field_simp
    ring
  rw [e1]
  have f1 : 8 / P ^ 7 ≤ 8 := div_le_self (by norm_num) (one_le_pow₀ hP1)
  have f2 : A * B / P ≤ 100 * L ^ 2 := by rw [div_le_iff₀ hP0]; linarith
  have map_ring_bifiltration_exp_mul_exp : (1 + Real.log A) ^ 2 ≤ 4 * L ^ 2 := by
    have g1 : 0 ≤ 1 + Real.log A := by linarith
    have g2 : 1 + Real.log A ≤ 2 * L := by linarith
    calc (1 + Real.log A) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ g1 g2 2
      _ = 4 * L ^ 2 := by ring
  have lie_bracket_matrix_intertwine : 0 ≤ A * B / P := by positivity
  have trace_matrix_mul_vec_eq_zero : 1 ≤ L ^ 2 := one_le_pow₀ coefficient_norm_4
  have bracket_eq_zero_of_fixed : 1 + A * B / P ≤ 101 * L ^ 2 := by linarith
  have bracket_map_of_fixed_vector : 1 ≤ L ^ 6 := one_le_pow₀ coefficient_norm_4
  have measure_bound_at_eight : (4 : ℝ) * 10 ^ 5 * (101 * L ^ 2) * (100 * L ^ 2) * (4 * L ^ 2) = 16160000000 * L ^ 6 := by ring
  calc 8 / P ^ 7 + 4 + 4 * 10 ^ 5 * (1 + A * B / P) * (A * B / P) * (1 + Real.log A) ^ 2
      ≤ 8 + 4 + 4 * 10 ^ 5 * (101 * L ^ 2) * (100 * L ^ 2) * (4 * L ^ 2) := by gcongr
    _ ≤ 17 * 10 ^ 9 * L ^ 6 := by rw [measure_bound_at_eight]; linarith

private theorem weighted_product_le_tenth {T S L : ℝ} (hL : (10 : ℝ) ^ 11 ≤ L) (hT : T ≤ 17 * 10 ^ 9 * L ^ 6)
    (hS0 : 0 ≤ S) (hS : S ≤ 9600 / L ^ 10) : 48 ^ 3 * (48 ^ 2 * T * S) ≤ 1 / 10 := by
  have h_lt_325 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have exponential_coordinates : ((10 : ℝ) ^ 11) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
  calc 48 ^ 3 * (48 ^ 2 * T * S) ≤ 48 ^ 3 * (48 ^ 2 * (17 * 10 ^ 9 * L ^ 6) * (9600 / L ^ 10)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num)) hS hS0 (by positivity)
    _ = 48 ^ 5 * 17 * 10 ^ 9 * 9600 / L ^ 4 := by field_simp
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        norm_num at exponential_coordinates ⊢
        linarith

omit [Fact p.Prime] in
theorem floor_cutoff_bounds (hp : weierstrass_degree_bound_1 ≤ p) {y : ℝ} (hy : Real.log p ^ 20 ≤ y) (hy' : y ≤ (p : ℝ) ^ (9 / 10 : ℝ)) :
    1 ≤ ⌊Real.log p * √(p / y)⌋₊ ∧ ⌊Real.log p * √(p / y)⌋₊ ≤ ⌊100 * Real.log p * √(p * y)⌋₊ ∧
      4 * ⌊100 * Real.log p * √(p * y)⌋₊ < p ∧ 48 * ⌊Real.log p * √(p / y)⌋₊ < p ∧
      48 ^ 3 * (48 ^ 2 * ((4 * p * (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9) + (4 * p + 4 * (10 ^ 5 *
        (1 + ⌊Real.log p * √(p / y)⌋₊ * ⌊100 * Real.log p * √(p * y)⌋₊ / p) *
        (⌊Real.log p * √(p / y)⌋₊ * ⌊100 * Real.log p * √(p * y)⌋₊) * (1 + Real.log ⌊Real.log p * √(p / y)⌋₊) ^ 2))) / p) *
        √(48 ^ 2 * (10 ^ 4 * (1 + √(p / y)) ^ 2 / p))) ≤ 1 / 10 := by
  obtain ⟨hpe, hL⟩ := prime_exp_log_and_log_bound hp
  obtain ⟨h_ne_zero_132, h_ne_zero_646, hq⟩ := exp_twentieth_log_prime_bounds hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  set q := Real.exp (L / 20)
  have tan_101 : 0 < q := Real.exp_pos _
  have hP0 : 0 < P := by rw [hpe]; exact Real.exp_pos _
  have coefficient_norm_4 : 1 ≤ L := le_trans (by norm_num) hL
  have h_loc_102 : P ^ (9 / 10 : ℝ) = q ^ 18 := by
    rw [Real.rpow_def_of_pos hP0, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h_loc_102] at hy'
  have h_loc_13970 : L ^ 2 / 800 ≤ q := by
    have := half_sq_le_exp (by linarith : (0 : ℝ) ≤ L / 20)
    linarith [show (L / 20) ^ 2 / 2 = L ^ 2 / 800 by ring]
  have tangent_size_one_of_height_axioms : 1 ≤ q := le_trans (by norm_num) hq
  have h_lt_681 : 400 * L < q := by nlinarith
  have hy1 : 1 ≤ y := le_trans (one_le_pow₀ coefficient_norm_4) hy
  have hy0 : 0 < y := by linarith
  have h_loc_15097 : P / y ≤ P := div_le_self hP0.le hy1
  have hr1 : 1 ≤ √(P / y) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hy0, one_mul, ← h_ne_zero_132]
    calc y ≤ q ^ 18 := hy'
      _ ≤ q ^ 20 := pow_le_pow_right₀ tangent_size_one_of_height_axioms (by norm_num)
  have h_loc_13194 : √(P / y) ≤ q ^ 10 := by rw [h_ne_zero_646]; exact Real.sqrt_le_sqrt h_loc_15097
  have hbq : √(P * y) ≤ q ^ 19 := by
    rw [show q ^ 19 = √((q ^ 19) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [← h_ne_zero_132]
    calc q ^ 20 * y ≤ q ^ 20 * q ^ 18 := mul_le_mul_of_nonneg_left hy' (by positivity)
      _ = (q ^ 19) ^ 2 := by ring
  have h_loc_5812 : √(P / y) * √(P * y) = P := by
    rw [← Real.sqrt_mul (div_nonneg hP0.le hy0.le), show P / y * (P * y) = P ^ 2 by field_simp]
    exact Real.sqrt_sq hP0.le
  set a := L * √(P / y) with ha
  set b := 100 * L * √(P * y) with hb
  have harnack_imaginary_part : 1 ≤ a := by nlinarith
  have hab : a ≤ b := by
    have : √(P / y) ≤ √(P * y) := Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by positivity
  have hAa : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le (by linarith)
  have h_loc_7283 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le analytic_polynomial_condition_of_special_linear
  have hA1 : 1 ≤ ⌊a⌋₊ := (Nat.one_le_floor_iff a).mpr harnack_imaginary_part
  have h_loc_22436 : (1 : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast hA1
  refine ⟨hA1, Nat.floor_le_floor hab, ?_, ?_, ?_⟩
  · have : (4 * ⌊b⌋₊ : ℝ) < P := by
      rw [← h_ne_zero_132]
      calc (4 * ⌊b⌋₊ : ℝ) ≤ 4 * b := by linarith
        _ ≤ 4 * (100 * L * q ^ 19) := by rw [hb]; gcongr
        _ < q * q ^ 19 := by nlinarith [pow_pos tan_101 19]
        _ = q ^ 20 := by ring
    exact (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact this)
  · have : (48 * ⌊a⌋₊ : ℝ) < P := by
      rw [← h_ne_zero_132]
      have h_le_3736 : q ≤ q ^ 10 := le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)
      calc (48 * ⌊a⌋₊ : ℝ) ≤ 48 * a := by linarith
        _ ≤ 48 * (L * q ^ 10) := by rw [ha]; gcongr
        _ < q ^ 10 * q ^ 10 := by nlinarith [pow_pos tan_101 10]
        _ = q ^ 20 := by ring
    exact (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact this)
  · set A : ℝ := (⌊a⌋₊ : ℝ)
    set B : ℝ := (⌊b⌋₊ : ℝ)
    have hAB : A * B ≤ 100 * L ^ 2 * P := by
      calc A * B ≤ a * b := mul_le_mul hAa h_loc_7283 (by positivity) (by linarith)
        _ = 100 * L ^ 2 * (√(P / y) * √(P * y)) := by rw [ha, hb]; ring
        _ = 100 * L ^ 2 * P := by rw [h_loc_5812]
    have h_le_7367 : 0 ≤ Real.log A := Real.log_nonneg h_loc_22436
    have h_mem_1284 : Real.log A ≤ 3 / 2 * L - 1 := by
      have h1 : Real.log A ≤ Real.log (L * q ^ 10) :=
        Real.log_le_log (by linarith) (hAa.trans (by rw [ha]; gcongr))
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h1
      have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L)
      push_cast at h1
      linarith
    have hP1 : 1 ≤ P := by rw [← h_ne_zero_132]; exact one_le_pow₀ tangent_size_one_of_height_axioms
    exact weighted_product_le_tenth hL
      (logarithmic_tail_estimate hP1 coefficient_norm_4 (by positivity) (by positivity) hAB h_le_7367 h_mem_1284)
      (Real.sqrt_nonneg _) (sqrt_ratio_le_inv_log_pow hP0 hy0 coefficient_norm_4 hy hr1)


end PrimeMatrixArithmetic

end weierstrass_dedekind_criterion

end Corollaries_1
