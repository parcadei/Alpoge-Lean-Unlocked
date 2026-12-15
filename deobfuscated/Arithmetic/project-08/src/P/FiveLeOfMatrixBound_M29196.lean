module
public import P.LowerLeftEntryNonzero_M83607

@[expose] public section

namespace Corollaries_1.PrimeResidues_3

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def prime_modulus_bound_1 (n : ℕ) : ℕ := 2 ^ 2 ^ n

theorem degree_bound_eq_residue_bound : weierstrass_degree_bound_1 = prime_modulus_bound_1 160 := rfl

theorem log_le_of_prime_threshold (n : ℕ) (hp : prime_modulus_bound_1 n ≤ p) : (2 : ℝ) ^ n * log 2 ≤ log p := by
  unfold prime_modulus_bound_1 at hp
  have h1 : ((2 : ℝ) ^ 2 ^ n) ≤ p := by exact_mod_cast hp
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  exact h2

theorem log_and_pow_le_of_threshold (hp : weierstrass_degree_bound_1 ≤ p) : (2 : ℝ) ^ 150 ≤ log p := by
  rw [degree_bound_eq_residue_bound] at hp
  have h := log_le_of_prime_threshold 160 hp
  have h2 := Real.log_two_gt_d9
  have h3 : (2 : ℝ) ^ 150 ≤ 2 ^ 160 * 0.6931471803 := by norm_num
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) 160]

theorem log_sq_le_rpow_3 (hp : weierstrass_degree_bound_1 ≤ p) :
    (10 : ℝ) ^ 6 * log p ^ 2 ≤ (p : ℝ) ^ (1 / 20 : ℝ) := by
  have hL := log_and_pow_le_of_threshold hp
  have hp0 : (0 : ℝ) < p := by
    have : (0 : ℝ) < log p := lt_of_lt_of_le (by positivity) hL
    exact_mod_cast (Nat.pos_of_ne_zero fun h => by simp [h] at this)
  rw [Real.rpow_def_of_pos hp0]
  have hx : 0 ≤ log p * (1 / 20) := by
    have : (0 : ℝ) ≤ log p := le_trans (by positivity) hL
    positivity
  have he := Real.pow_div_factorial_le_exp (log p * (1 / 20)) hx 3
  have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at he
  have hL' : (10 : ℝ) ^ 11 ≤ log p := le_trans (by norm_num) hL
  clear hp
  have hk : (log p * (1 / 20)) ^ 3 / 6 = log p ^ 3 / 48000 := by ring
  rw [hk] at he
  have hm := mul_nonneg (sub_nonneg.2 hL') (sq_nonneg (log p))
  nlinarith

theorem five_le_prime_threshold (n : ℕ) (hn : 2 ≤ n) : 5 ≤ prime_modulus_bound_1 n := by
  unfold prime_modulus_bound_1
  calc 5 ≤ 2 ^ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)

omit [Fact p.Prime] in
theorem five_le_of_matrix_bound (hp : weierstrass_degree_bound_1 ≤ p) : 5 ≤ p := by
  rw [degree_bound_eq_residue_bound] at hp
  exact (five_le_prime_threshold 160 (by norm_num)).trans hp

theorem two_ne_zero_of_five_le (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem two_div_prime_le_inv_log (hp : weierstrass_degree_bound_1 ≤ p) : 2 / (p : ℝ) ≤ 1 / log p := by
  have hL := log_and_pow_le_of_threshold hp
  have h_loc_11313 : 0 < log p := lt_of_lt_of_le (by positivity) hL
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp0)
  rw [Real.log_sqrt hp0.le] at hs
  have hsq := Real.sq_sqrt hp0.le
  rw [div_le_div_iff₀ hp0 h_loc_11313]
  clear hp hL
  nlinarith [sq_nonneg (√(p : ℝ) - 2)]

theorem moderate_height_error_le_inv_log (hp : weierstrass_degree_bound_1 ≤ p) {y : ℝ} (hy1 : log p ^ 20 ≤ y)
    (hy2 : y ≤ (p : ℝ) ^ (9 / 10 : ℝ)) :
    100 * (1 + √(p / y)) / √p * ((10 ^ 11 * p * log p ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p) ≤
      1 / log p := by
  have hL := log_and_pow_le_of_threshold hp
  set L := log (p : ℝ) with h_loc_21268
  have trace_nondegenerate : (10 : ℝ) ^ 5 ≤ L := le_trans (by norm_num) hL
  have h_loc_11313 : 0 < L := lt_of_lt_of_le (by norm_num) trace_nondegenerate
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have five_le_prime_1 : (5 : ℝ) ≤ p := by exact_mod_cast five_le_of_matrix_bound hp
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
  clear hp hL
  have hyp : y ≤ p := by
    refine hy2.trans ?_
    calc (p : ℝ) ^ (9 / 10 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = p := Real.rpow_one _
  set a := √(p : ℝ) with ha
  set b := √y with hb
  have analytic_polynomial_condition_of_special_linear : 0 < b := Real.sqrt_pos.2 hy0
  have hba : b ≤ a := Real.sqrt_le_sqrt hyp
  have normalizer_reduction_1 : L ^ 10 ≤ b := by
    rw [hb, Real.le_sqrt (by positivity) hy0.le]
    calc (L ^ 10) ^ 2 = L ^ 20 := by ring
      _ ≤ y := hy1
  have hpy : √((p : ℝ) / y) = a / b := Real.sqrt_div' _ hy0.le
  have he1 : 100 * (1 + √((p : ℝ) / y)) / a ≤ 200 / L ^ 10 := by
    rw [hpy, div_le_div_iff₀ (lt_of_lt_of_le analytic_polynomial_condition_of_special_linear hba) (by positivity)]
    have h1 : L ^ 10 * (a / b) ≤ a := by
      calc L ^ 10 * (a / b) ≤ b * (a / b) :=
            mul_le_mul_of_nonneg_right normalizer_reduction_1 (div_nonneg (Real.sqrt_nonneg _) analytic_polynomial_condition_of_special_linear.le)
        _ = a := by field_simp
    nlinarith [normalizer_reduction_1, hba]
  have height_bound_scaled_monomial : (10 ^ 11 * p * L ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p ≤ 10 ^ 11 * L ^ 6 + 1 := by
    have h7 : (4 : ℝ) ≤ (p : ℝ) ^ 7 := by
      calc (4 : ℝ) ≤ 5 ^ 7 := by norm_num
        _ ≤ (p : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) five_le_prime_1 7
    have : (10 ^ 11 * p * L ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p = 10 ^ 11 * L ^ 6 + 4 / (p : ℝ) ^ 7 := by
      field_simp
      ring
    rw [this]
    have : 4 / (p : ℝ) ^ 7 ≤ 1 := by rw [div_le_one (by positivity)]; exact h7
    linarith
  have hnn : 0 ≤ (10 ^ 11 * p * L ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p := by positivity
  calc 100 * (1 + √((p : ℝ) / y)) / a * ((10 ^ 11 * p * L ^ 6 + 2 * p * (2 / (p : ℝ) ^ 7)) / p)
        ≤ 200 / L ^ 10 * (10 ^ 11 * L ^ 6 + 1) :=
        mul_le_mul he1 height_bound_scaled_monomial hnn (by positivity)
    _ ≤ 1 / L := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) h_loc_11313]
        have period_coordinates_2 : (4 * 10 ^ 13 : ℝ) ≤ L ^ 3 := by
          calc (4 * 10 ^ 13 : ℝ) ≤ (10 ^ 5) ^ 3 := by norm_num
            _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) trace_nondegenerate 3
        have matrix_polynomial_data_1 : 1 ≤ L ^ 6 := one_le_pow₀ (by linarith)
        have padic_lie_comparison_2 : 0 ≤ L ^ 7 := by positivity
        calc 200 * (10 ^ 11 * L ^ 6 + 1) * L ≤ 200 * (2 * 10 ^ 11 * L ^ 6) * L := by
              nlinarith
          _ = 4 * 10 ^ 13 * L ^ 7 := by ring
          _ ≤ L ^ 3 * L ^ 7 := mul_le_mul_of_nonneg_right period_coordinates_2 padic_lie_comparison_2
          _ = 1 * L ^ 10 := by ring

theorem large_height_error_le_inv_log (hp : weierstrass_degree_bound_1 ≤ p) {y : ℝ} (hy : (p : ℝ) ^ (9 / 10 : ℝ) < y) :
    2 * p * (100 * (1 + √(p / y)) / √p) ^ 3 ≤ 1 / log p := by
  have hL := log_and_pow_le_of_threshold hp
  have ht := log_sq_le_rpow_3 hp
  set L := log (p : ℝ) with h_loc_21268
  have trace_nondegenerate : (10 : ℝ) ^ 5 ≤ L := le_trans (by norm_num) hL
  have h_loc_11313 : 0 < L := lt_of_lt_of_le (by norm_num) trace_nondegenerate
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set t := (p : ℝ) ^ (1 / 20 : ℝ) with h_arg_10601
  have exc_101 : 0 < t := Real.rpow_pos_of_pos hp0 _
  have ten_101 : ∀ k : ℕ, t ^ k = (p : ℝ) ^ ((k : ℝ) / 20) := by
    intro k
    rw [h_arg_10601, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  have h_le_7115 : (p : ℝ) = t ^ 20 := by rw [ten_101]; norm_num
  have h_loc_24654 : √(p : ℝ) = t ^ 10 := by rw [Real.sqrt_eq_rpow, ten_101]; norm_num
  have h_le_5742 : (p : ℝ) ^ (9 / 10 : ℝ) = t ^ 18 := by rw [ten_101]; norm_num
  have hy0 : 0 < y := lt_trans (by positivity) hy
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := Real.one_le_rpow hp1 (by norm_num)
  clear hp hL
  set s := √((p : ℝ) / y) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hst : s ≤ t := by
    rw [hs, Real.sqrt_le_left exc_101.le]
    rw [div_le_iff₀ hy0, h_le_7115]
    rw [h_le_5742] at hy
    nlinarith [pow_pos exc_101 18]
  rw [h_loc_24654, h_le_7115]
  have hlo_102 : (100 * (1 + s) / t ^ 10) ^ 3 ≤ 8 * 10 ^ 6 / t ^ 27 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 100 * (1 + s) ≤ 200 * t := by linarith
    have h2 : (100 * (1 + s)) ^ 3 ≤ (200 * t) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    calc (100 * (1 + s)) ^ 3 * t ^ 27 ≤ (200 * t) ^ 3 * t ^ 27 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 8 * 10 ^ 6 * (t ^ 10) ^ 3 := by ring
  calc 2 * t ^ 20 * (100 * (1 + s) / t ^ 10) ^ 3 ≤ 2 * t ^ 20 * (8 * 10 ^ 6 / t ^ 27) :=
        mul_le_mul_of_nonneg_left hlo_102 (by positivity)
    _ = 16 * 10 ^ 6 / t ^ 7 := by field_simp; ring
    _ ≤ 1 / L := by
        rw [div_le_div_iff₀ (by positivity) h_loc_11313]
        have h1 : 16 * 10 ^ 6 * L ≤ t := by
          calc 16 * 10 ^ 6 * L ≤ 10 ^ 6 * L ^ 2 := by nlinarith
            _ ≤ t := ht
        have h2 : t ≤ t ^ 7 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
        linarith





def modular_vector_condition (p : ℕ) (y : ℝ) (v : Fin 2 → ZMod p) : Prop :=
  ∃ a' b' : ℤ, v 1 = 48 * a' ∧ 2 * v 0 = b' ∧ |(a' : ℝ)| ≤ log p * √(p / y) ∧
    |(b' : ℝ)| ≤ 100 * log p * √(p * y)

open Classical in
noncomputable def modular_matrix_index (y : ℝ) (g : SL(2, ZMod p)) : ℕ :=
  (Finset.univ.filter fun v : Fin 2 → ZMod p => modular_vector_condition p y v ∧ modular_vector_condition p y (g.1 *ᵥ v)).card

theorem two_pow_twenty_le_prime_threshold (n : ℕ) (hn : 5 ≤ n) : 2 ^ 20 ≤ prime_modulus_bound_1 n := by
  unfold prime_modulus_bound_1
  exact Nat.pow_le_pow_right (by norm_num) ((show 20 ≤ 2 ^ 5 by norm_num).trans
    (Nat.pow_le_pow_right (by norm_num) hn))

omit [Fact p.Prime] in
theorem million_lt_of_degree_bound (hp : weierstrass_degree_bound_1 ≤ p) : 10 ^ 6 < p := by
  rw [degree_bound_eq_residue_bound] at hp
  exact lt_of_lt_of_le (by norm_num) ((two_pow_twenty_le_prime_threshold 160 (by norm_num)).trans hp)

theorem cast_ne_zero_of_pos_lt_prime {n : ℕ} (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hn h) (by omega)

noncomputable def matrix_quadratic_form (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    QuadraticForm (ZMod p) (Fin 2 → ZMod p) :=
  (-9216 * J 0 1) • QuadraticMap.proj 0 0 + (96 * (J 1 1 - J 0 0)) • QuadraticMap.proj 0 1 +
    J 1 0 • QuadraticMap.proj 1 1

theorem transformed_quadratic_value (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) :
    matrix_quadratic_form J v = binary_quadratic_value J ![v 1, 96 * v 0] := by
  simp only [matrix_quadratic_form, binary_quadratic_value, _root_.add_apply, QuadraticMap.smul_apply,
    QuadraticMap.proj_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  ring

theorem quadratic_form_of_opposite_eigenvectors (hp : weierstrass_degree_bound_1 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) :
    (∀ v, (∀ u, QuadraticMap.polar (matrix_quadratic_form J) v u = 0) → v = 0) ∧ matrix_quadratic_form J ![0, 1] ≠ 0 := by
  have five_le_prime_1 : 5 ≤ p := by have := million_lt_of_degree_bound hp; omega
  have blo_104 := lower_left_entry_nonzero five_le_prime_1 hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
  obtain ⟨trace_bound_of_entry_bounds, dif_105⟩ := matrix_trace_and_determinant five_le_prime_1 hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
  have hK : (36864 : ZMod p) ≠ 0 := by
    exact_mod_cast cast_ne_zero_of_pos_lt_prime (p := p) (n := 36864) (by norm_num)
      (by have := million_lt_of_degree_bound hp; omega)
  have hD : (36864 : ZMod p) * c ^ 2 ≠ 0 := mul_ne_zero hK (pow_ne_zero 2 hc)
  refine ⟨fun v wed_100 => ?_, ?_⟩
  · have e0 := wed_100 ![1, 0]
    have e1 := wed_100 ![0, 1]
    simp only [QuadraticMap.polar, matrix_quadratic_form, _root_.add_apply, QuadraticMap.smul_apply,
      QuadraticMap.proj_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e0 e1
    rw [trace_bound_of_entry_bounds] at e0 e1 dif_105
    have hs : (36864 * c ^ 2) * v 0 = 0 := by
      linear_combination (-2 * J 1 0) * e0 + (-192 * J 0 0) * e1 + 36864 * v 0 * dif_105
    have ht : (36864 * c ^ 2) * v 1 = 0 := by
      linear_combination (-192 * J 0 0) * e0 + (18432 * J 0 1) * e1 + 36864 * v 1 * dif_105
    funext i
    fin_cases i
    · exact (mul_eq_zero.1 hs).resolve_left hD
    · exact (mul_eq_zero.1 ht).resolve_left hD
  · rw [transformed_quadratic_value]
    simp only [binary_quadratic_value, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simpa using blo_104

theorem mem_int_interval_of_abs_le {a' : ℤ} {N : ℕ} {x : ℝ} (h1 : |(a' : ℝ)| ≤ x) (h2 : x < N + 1) :
    a' ∈ Finset.Icc (-N : ℤ) N := by
  have h3 : |a'| < (N : ℤ) + 1 := by
    have : ((|a'| : ℤ) : ℝ) < ((N : ℤ) : ℝ) + 1 := by
      rw [Int.cast_abs]; push_cast; linarith
    exact_mod_cast this
  rw [Finset.mem_Icc]
  constructor <;> linarith [neg_abs_le a', le_abs_self a']

theorem vector_eq_of_coordinates {v : Fin 2 → ZMod p} {a' b' : ℤ} (h2 : (2 : ZMod p) ≠ 0)
    (h1 : v 1 = 48 * a') (h0 : 2 * v 0 = b') : v = ![(b' : ZMod p) / 2, 48 * a'] := by
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [← h0]
    field_simp
  · simp [h1]

theorem scaled_binary_quadratic_value (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h2 : (2 : ZMod p) ≠ 0)
    (a' b' : ℤ) : matrix_quadratic_form J ![(a' : ZMod p), b'] = 4 * binary_quadratic_value J ![(b' : ZMod p) / 2, 48 * a'] := by
  rw [transformed_quadratic_value]
  simp only [binary_quadratic_value, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

open Classical in
theorem card_residue_pairs_bound (hp : weierstrass_degree_bound_1 ≤ p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (y : ℝ)
    (A B : ℕ) (hA : log p * √(p / y) < A + 1) (hB : 100 * log p * √(p * y) < B + 1) (s : ℤˣ) :
    (Finset.univ.filter fun z : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
      modular_vector_condition p y z.1 ∧ modular_vector_condition p y z.2 ∧ binary_quadratic_value J z.2 = (s : ℤ) * binary_quadratic_value J z.1).card ≤
    (((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z =>
          matrix_quadratic_form J ![z.1.1, z.1.2] = (s : ℤ) * matrix_quadratic_form J ![z.2.1, z.2.2]).card := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast cast_ne_zero_of_pos_lt_prime (p := p) (n := 2) (by norm_num)
      (by have := million_lt_of_degree_bound hp; omega)
  refine Finset.card_le_card_of_surjOn
    (fun z => (![(z.2.2 : ZMod p) / 2, 48 * z.2.1], ![(z.1.2 : ZMod p) / 2, 48 * z.1.1])) ?_
  rintro ⟨v, w⟩ hvw
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hvw
  obtain ⟨⟨a₁, b₁, hv1, height_cons_one_le_sum, ha₁, hb₁⟩, ⟨a₂, b₂, hw1, hw0, ha₂, hb₂⟩, hQ⟩ := hvw
  have wed_100 := vector_eq_of_coordinates h2 hv1 height_cons_one_le_sum
  have hw := vector_eq_of_coordinates h2 hw1 hw0
  refine ⟨((a₂, b₂), (a₁, b₁)), ?_, ?_⟩
  · simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq]
    refine ⟨⟨⟨mem_int_interval_of_abs_le ha₂ hA, mem_int_interval_of_abs_le hb₂ hB⟩,
      mem_int_interval_of_abs_le ha₁ hA, mem_int_interval_of_abs_le hb₁ hB⟩, ?_⟩
    rw [scaled_binary_quadratic_value J h2, scaled_binary_quadratic_value J h2, ← wed_100, ← hw, hQ]
    ring
  · simp only [wed_100, hw]

open Classical in
theorem special_linear_fiber_sum (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) (y : ℝ) :
    ∑ g ∈ special_linear_fiber J, modular_matrix_index y g ≤ (special_linear_fiber J).card +
      2 * ((Finset.univ.filter fun z : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
          modular_vector_condition p y z.1 ∧ modular_vector_condition p y z.2 ∧
            binary_quadratic_value J z.2 = (((1 : ℤˣ) : ℤ) : ZMod p) * binary_quadratic_value J z.1).card +
        (Finset.univ.filter fun z : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
          modular_vector_condition p y z.1 ∧ modular_vector_condition p y z.2 ∧
            binary_quadratic_value J z.2 = (((-1 : ℤˣ) : ℤ) : ZMod p) * binary_quadratic_value J z.1).card) := by
  set N := special_linear_fiber J
  set R : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → Prop := fun v w =>
    modular_vector_condition p y v ∧ modular_vector_condition p y w ∧ (binary_quadratic_value J w = binary_quadratic_value J v ∨ binary_quadratic_value J w = -binary_quadratic_value J v)
    with hR
  have wed_100 : ∀ v : Fin 2 → ZMod p, (N.filter fun g => modular_vector_condition p y v ∧ modular_vector_condition p y (g.1 *ᵥ v)).card ≤
      (if v = 0 then N.card else 0) + 2 * (Finset.univ.filter fun w => R v w).card := by
    intro v
    by_cases h0 : v = 0
    · rw [if_pos h0]
      exact (Finset.card_filter_le _ _).trans (Nat.le_add_right _ _)
    · rw [if_neg h0, zero_add]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun g : SL(2, ZMod p) => g.1 *ᵥ v)
        (t := Finset.univ.filter fun w => R v w)]
      · calc _ ≤ ∑ w ∈ Finset.univ.filter (fun w => R v w), 2 := by
              refine Finset.sum_le_sum fun w _ => ?_
              refine le_trans (Finset.card_le_card ?_) (prime_matrix_vector_criterion hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear h0 w)
              intro g hg
              simp only [Finset.mem_filter] at hg ⊢
              exact ⟨hg.1.1, hg.2⟩
          _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · intro g hg
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and, hR] at hg ⊢
        exact ⟨hg.2.1, hg.2.2, binary_quadratic_value_eq_or_neg hg.1 v⟩
  have hsum : ∑ g ∈ N, modular_matrix_index y g =
      ∑ v : Fin 2 → ZMod p, (N.filter fun g => modular_vector_condition p y v ∧ modular_vector_condition p y (g.1 *ᵥ v)).card := by
    unfold modular_matrix_index
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h_le_1890 : ∑ v : Fin 2 → ZMod p, (Finset.univ.filter fun w => R v w).card =
      (Finset.univ.filter fun z : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => R z.1 z.2).card := by
    simp only [Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have exists_linear_derivation_matrix : (Finset.univ.filter fun z : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => R z.1 z.2).card ≤
      (Finset.univ.filter fun z : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
          modular_vector_condition p y z.1 ∧ modular_vector_condition p y z.2 ∧
            binary_quadratic_value J z.2 = (((1 : ℤˣ) : ℤ) : ZMod p) * binary_quadratic_value J z.1).card +
        (Finset.univ.filter fun z : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
          modular_vector_condition p y z.1 ∧ modular_vector_condition p y z.2 ∧
            binary_quadratic_value J z.2 = (((-1 : ℤˣ) : ℤ) : ZMod p) * binary_quadratic_value J z.1).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hR] at hz ⊢
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
    tauto
  calc ∑ g ∈ N, modular_matrix_index y g = _ := hsum
    _ ≤ ∑ v : Fin 2 → ZMod p, ((if v = 0 then N.card else 0) +
          2 * (Finset.univ.filter fun w => R v w).card) := Finset.sum_le_sum fun v _ => wed_100 v
    _ = N.card + 2 * ∑ v, (Finset.univ.filter fun w => R v w).card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
        simp
    _ ≤ _ := by
        rw [h_le_1890]
        gcongr

theorem log_window_bounds (hp : weierstrass_degree_bound_1 ≤ p) {y : ℝ} (hy1 : log p ^ 20 ≤ y)
    (hy2 : y ≤ (p : ℝ) ^ (9 / 10 : ℝ)) :
    1 ≤ ⌊log p * √(p / y)⌋₊ ∧ ⌊log p * √(p / y)⌋₊ ≤ ⌊100 * log p * √(p * y)⌋₊ ∧
      4 * ⌊100 * log p * √(p * y)⌋₊ < p ∧
      10 ^ 5 * (1 + (⌊log p * √(p / y)⌋₊ : ℝ) * ⌊100 * log p * √(p * y)⌋₊ / p) *
        ((⌊log p * √(p / y)⌋₊ : ℝ) * ⌊100 * log p * √(p * y)⌋₊) *
        (1 + log (⌊log p * √(p / y)⌋₊ : ℝ)) ^ 2 ≤ 5 * 10 ^ 9 * p * log p ^ 6 := by
  have hL := log_and_pow_le_of_threshold hp
  have hLp := log_sq_le_rpow_3 hp
  set L := log (p : ℝ) with h_loc_21268
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have coefficient_norm_4 : 1 ≤ L := le_trans (by norm_num) hL
  clear hL
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ coefficient_norm_4
  have h_loc_9324 : 1 ≤ y := le_trans (one_le_pow₀ coefficient_norm_4) hy1
  have hy0 : 0 < y := by linarith
  have hyp : y ≤ p := hy2.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hp1 (show (9 / 10 : ℝ) ≤ 1 by norm_num))
  set X := L * √(p / y) with h_loc_21112
  set Y := 100 * L * √(p * y) with h_loc_21456
  have h_le_855 : 1 ≤ p / y := by rw [le_div_iff₀ hy0]; linarith
  have h_le_7972 : 1 ≤ √(p / y) := Real.one_le_sqrt.2 h_le_855
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le coefficient_norm_4 h_le_7972
  have hXY : X ≤ Y := by
    have h1 : √(p / y) ≤ √(p * y) := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ hy0, mul_assoc]
      simpa using mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h_loc_9324 h_loc_9324) hp0.le)
    have h0 : 0 ≤ √(p * y) := Real.sqrt_nonneg _
    calc X = L * √(p / y) := rfl
      _ ≤ L * √(p * y) := by gcongr
      _ ≤ 100 * L * √(p * y) := by
        have := mul_nonneg (le_trans zero_le_one coefficient_norm_4) h0
        linarith
  have hA1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX1)
  have hAB : ⌊X⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_le_floor hXY
  have h_mem_1528 : 0 ≤ Y := by positivity
  have scale_eq : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le h_mem_1528
  have h_le_5470 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have h_loc_24654 : √(p * y) ≤ (p : ℝ) ^ (19 / 20 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    have e : (p : ℝ) ^ ((19 / 20 : ℝ) * ((2 : ℕ) : ℝ)) = p * p ^ (9 / 10 : ℝ) := by
      rw [show (19 / 20 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 9 / 10 by norm_num, Real.rpow_add hp0,
        Real.rpow_one]
    rw [e]
    gcongr
  have hsplit : (p : ℝ) = p ^ (1 / 20 : ℝ) * p ^ (19 / 20 : ℝ) := by
    rw [← Real.rpow_add hp0]; norm_num
  have finsupp_identity : 4 * ⌊Y⌋₊ < p := by
    have hq : 0 < (p : ℝ) ^ (19 / 20 : ℝ) := by positivity
    have h_loc_8826 : 400 * L < (p : ℝ) ^ (1 / 20 : ℝ) := by
      have h_le_2234 : L ≤ L ^ 2 := by
        rw [sq]; simpa using mul_le_mul_of_nonneg_left coefficient_norm_4 (le_trans zero_le_one coefficient_norm_4)
      linarith
    have : 4 * (⌊Y⌋₊ : ℝ) < p := by
      calc 4 * (⌊Y⌋₊ : ℝ) ≤ 4 * Y := by linarith
        _ = 400 * L * √(p * y) := by rw [h_loc_21456]; ring
        _ ≤ 400 * L * p ^ (19 / 20 : ℝ) := by gcongr
        _ < p ^ (1 / 20 : ℝ) * p ^ (19 / 20 : ℝ) := mul_lt_mul_of_pos_right h_loc_8826 hq
        _ = p := hsplit.symm
    exact_mod_cast this
  have h_loc_17066 : X * Y = 100 * L ^ 2 * p := by
    have : √(p / y) * √(p * y) = p := by
      rw [← Real.sqrt_mul (by positivity), show (p : ℝ) / y * (p * y) = (p : ℝ) ^ 2 by
        field_simp]
      exact Real.sqrt_sq hp0.le
    calc X * Y = 100 * L ^ 2 * (√(p / y) * √(p * y)) := by rw [h_loc_21112, h_loc_21456]; ring
      _ = _ := by rw [this]
  have h_le_3103 : L ≤ √p := by
    rw [Real.le_sqrt (by linarith) hp0.le]
    have : (p : ℝ) ^ (1 / 20 : ℝ) ≤ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 (show (1 / 20 : ℝ) ≤ 1 by norm_num)
    linarith [sq_nonneg L]
  have h_le_8709 : X ≤ p := by
    have h1 : √(p / y) ≤ √p := Real.sqrt_le_sqrt (div_le_self hp0.le h_loc_9324)
    calc X = L * √(p / y) := rfl
      _ ≤ √p * √p := mul_le_mul h_le_3103 h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = p := Real.mul_self_sqrt hp0.le
  have h_ne_zero_861 : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hA1
  have h_le_7367 : log (⌊X⌋₊ : ℝ) ≤ L := Real.log_le_log (by linarith) (h_le_5470.trans h_le_8709)
  have h_le_5632 : 0 ≤ log (⌊X⌋₊ : ℝ) := Real.log_nonneg h_ne_zero_861
  have height_bound_prod : (⌊X⌋₊ : ℝ) * ⌊Y⌋₊ ≤ 100 * L ^ 2 * p := by
    rw [← h_loc_17066]; exact mul_le_mul h_le_5470 scale_eq (by positivity) (by linarith)
  refine ⟨hA1, hAB, finsupp_identity, ?_⟩
  have t1 : 1 + (⌊X⌋₊ : ℝ) * ⌊Y⌋₊ / p ≤ 101 * L ^ 2 := by
    have : (⌊X⌋₊ : ℝ) * ⌊Y⌋₊ / p ≤ 100 * L ^ 2 := by rw [div_le_iff₀ hp0]; linarith
    linarith
  have t2 : (1 + log (⌊X⌋₊ : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) (show 1 + log (⌊X⌋₊ : ℝ) ≤ 2 * L by linarith) 2
    calc _ ≤ (2 * L) ^ 2 := h
      _ = 4 * L ^ 2 := by ring
  have abv_100 : 0 ≤ (p : ℝ) * L ^ 6 := by positivity
  calc 10 ^ 5 * (1 + (⌊X⌋₊ : ℝ) * ⌊Y⌋₊ / p) * ((⌊X⌋₊ : ℝ) * ⌊Y⌋₊) * (1 + log (⌊X⌋₊ : ℝ)) ^ 2
      ≤ 10 ^ 5 * (101 * L ^ 2) * (100 * L ^ 2 * p) * (4 * L ^ 2) := by gcongr
    _ = 4040000000 * ((p : ℝ) * L ^ 6) := by ring
    _ ≤ 5 * 10 ^ 9 * p * L ^ 6 := by linarith

theorem fiber_estimate_of_eigenvectors (h_loc_11661 : elliptic_reduction_hypothesis) (hp : weierstrass_degree_bound_1 ≤ p)
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p} {c : ZMod p} (hc : c ≠ 0)
    (haJ : a ᵥ* J = c • a) (h_loc_21236 : b ᵥ* J = -c • b) (ha0 : a 0 ≠ 0) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) {y : ℝ}
    (hy1 : log p ^ 20 ≤ y) (hy2 : y ≤ (p : ℝ) ^ (9 / 10 : ℝ)) :
    ∑ g ∈ special_linear_fiber J, (modular_matrix_index y g : ℝ) ≤ 10 ^ 11 * p * log p ^ 6 := by
  have five_le_prime_1 : 5 ≤ p := by have := million_lt_of_degree_bound hp; omega
  have coefficient_norm_4 : (1 : ℝ) ≤ log p := le_trans (by norm_num) (log_and_pow_le_of_threshold hp)
  obtain ⟨hA1, hAB, finsupp_identity, hE⟩ := log_window_bounds hp hy1 hy2
  have hnd := quadratic_form_of_opposite_eigenvectors hp hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear
  have decode_assignment := h_loc_11661 p (matrix_quadratic_form J) _ _ 1 hnd.1 hnd.2 hA1 hAB finsupp_identity
  have E2 := h_loc_11661 p (matrix_quadratic_form J) _ _ (-1) hnd.1 hnd.2 hA1 hAB finsupp_identity
  have scaled_corrections_mem_valuation_subring := (Nat.cast_le (α := ℝ)).2 (card_residue_pairs_bound hp J y _ _ (Nat.lt_floor_add_one _)
    (Nat.lt_floor_add_one _) 1)
  have BinaryPolynomial_1 := (Nat.cast_le (α := ℝ)).2 (card_residue_pairs_bound hp J y _ _ (Nat.lt_floor_add_one _)
    (Nat.lt_floor_add_one _) (-1))
  have h_loc_20465 := (Nat.cast_le (α := ℝ)).2 (special_linear_fiber_sum five_le_prime_1 hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear y)
  have hN := (Nat.cast_le (α := ℝ)).2 (card_special_linear_fiber_le five_le_prime_1 hc haJ h_loc_21236 ha0 analytic_polynomial_condition_of_special_linear)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h_loc_20465
  push_cast at hN
  have abv_100 : (p : ℝ) ≤ p * log p ^ 6 := by
    have : (1 : ℝ) ≤ log p ^ 6 := one_le_pow₀ coefficient_norm_4
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    calc (p : ℝ) = p * 1 := (mul_one _).symm
      _ ≤ p * log p ^ 6 := mul_le_mul_of_nonneg_left this hp0
  linarith

end Corollaries_1.PrimeResidues_3
