import P.TripleCoordinateTermNonneg_M60780

noncomputable section

open PowerSeries Finset

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.polynomial_degree_bound_condition_1

open PowerSeriesSeminorm

variable {R : Type} [CommRing R] {ν : RingSeminorm R} {r : ℝ}

private theorem truncated_norm_zero (N : ℕ) : triple_coordinate_term ν r N (0 : PowerSeries R) = 0 := by
  simp [triple_coordinate_term]

private theorem truncated_norm_mul_le_2 (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    triple_coordinate_term ν r (N + 1) (p * q) ≤ triple_coordinate_term ν r N p * triple_coordinate_term ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, triple_coordinate_succ_mul_variable]
  cases N with
  | zero =>
    have h0 : ∀ s : PowerSeries R, triple_coordinate_term ν r 0 (X * s) = 0 := fun s => by
      simp [triple_coordinate_term, coeff_zero_X_mul]
    rw [h0, h0]; simp
  | succ N =>
    rw [triple_coordinate_succ_mul_variable, triple_coordinate_succ_mul_variable, triple_coordinate_succ_mul_variable]
    calc r * (r * triple_coordinate_term ν r N (p' * q'))
        ≤ r * (r * (triple_coordinate_term ν r N p' * triple_coordinate_term ν r N q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (truncated_norm_mul_le_1 (ν := ν) hr N p' q') hr) hr
      _ = r * triple_coordinate_term ν r N p' * (r * triple_coordinate_term ν r N q') := by ring

private theorem truncated_norm_mul_sub_one_le (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R} {x y : ℝ}
    (hp : triple_coordinate_term ν r N (p - 1) ≤ x) (hq : triple_coordinate_term ν r N (q - 1) ≤ y) :
    triple_coordinate_term ν r N (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := triple_coordinate_term_nonneg (ν := ν) hr N (p - 1)
  have h0q := triple_coordinate_term_nonneg (ν := ν) hr N (q - 1)
  have e : p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) := by ring
  have h1 := triple_coordinate_term_subadditive (ν := ν) hr N ((p - 1) * (q - 1) + (p - 1)) (q - 1)
  have h2 := triple_coordinate_term_subadditive (ν := ν) hr N ((p - 1) * (q - 1)) (p - 1)
  have h3 := truncated_norm_mul_le_1 (ν := ν) hr N (p - 1) (q - 1)
  have hx : 0 ≤ x := h0p.trans hp
  have h4 := mul_le_mul hp hq h0q hx
  rw [e]
  linarith

private theorem truncated_norm_pow_sub_one_le (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : triple_coordinate_term ν r N (p - 1) ≤ x) (n : ℕ) : triple_coordinate_term ν r N (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [truncated_norm_zero]
  | succ n ih =>
    rw [pow_succ]
    have := truncated_norm_mul_sub_one_le (ν := ν) hr N ih hp
    calc triple_coordinate_term ν r N (p ^ n * p - 1) ≤ (1 + ((1 + x) ^ n - 1)) * (1 + x) - 1 := this
      _ = (1 + x) ^ (n + 1) - 1 := by ring

private theorem one_add_pow_le_linear_1 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 2 * n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h1 : 2 * n * x ≤ 1 := by nlinarith
    have := ih h1
    rw [pow_succ]
    nlinarith

private theorem geometric_tail_sum_le {q : ℝ} (tan_101 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q := by
  have key : ∀ n : ℕ, ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q - 2 * q ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : 0 ≤ q ^ (n + 1) := pow_nonneg tan_101 _
      have h2 : q ^ (n + 1 + 1) = q * q ^ (n + 1) := by ring
      nlinarith
  have := key n
  have : 0 ≤ q ^ (n + 1) := pow_nonneg tan_101 _
  linarith

private theorem coeff_pow_x_mul_eq_zero (W : PowerSeries R) {m k : ℕ} (h : m < k) : coeff m ((X * W) ^ k) = 0 := by
  rw [mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

theorem power_series_coefficient_estimate (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {a : ℕ} (ha : 0 < a) {t : R}
    (hat : (a : R) * t = 1) {T M B : ℝ} (hT : ν t ≤ T) (pol_110 : 1 ≤ T) (hM : 1 ≤ M) (hB : 1 ≤ B)
    {W E : PowerSeries R} (hW : constantCoeff W = 1) (hE : ∀ k, ν (coeff k E) ≤ M * B ^ k)
    (heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k)) (N : ℕ) :
    triple_coordinate_term ν (1 / (32 * a ^ 2 * T ^ 2 * M * B)) N (W - 1) ≤ 1 / 2 := by
  have harnack_imaginary_part : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have adj_101 : 0 < T := by linarith
  have first_period_eq : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have height_bound_prod : (1 : ℝ) ≤ a ^ 2 * T ^ 2 * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ harnack_imaginary_part) (one_le_pow₀ pol_110)) hM
  obtain ⟨r, h_arg_1849⟩ : ∃ r : ℝ, r = 1 / (32 * a ^ 2 * T ^ 2 * M * B) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [h_arg_1849]; positivity
  obtain ⟨η, h_arg_1263⟩ : ∃ η : ℝ, η = 1 / (4 * a ^ 2 * T) := ⟨_, rfl⟩
  have hlt_103 : 0 < η := by rw [h_arg_1263]; positivity
  have h_loc_10277 : (1 : ℝ) ≤ a * T := one_le_mul_of_one_le_of_one_le harnack_imaginary_part pol_110
  have h_loc_13417 : η ≤ 1 / 2 := by
    rw [h_arg_1263, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h_le_1731 : 2 * a * η ≤ 1 := by
    rw [h_arg_1263, mul_one_div, div_le_one (by positivity)]
    nlinarith
  have h_le_5262 : 2 * B * r ≤ 1 / 2 := by
    rw [h_arg_1849, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨x, h_arg_5451⟩ : ∃ x, x = W - 1 := ⟨_, rfl⟩
  have hx0 : constantCoeff x = 0 := by rw [h_arg_5451]; simp [hW]
  have he0 : coeff 0 E = 1 := by
    have h := heq 0
    rw [sum_range_one, pow_zero, mul_one, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, map_pow, hW,
      one_pow] at h
    exact h.symm
  obtain ⟨S, h_arg_6805⟩ : ∃ S, S = ∑ j ∈ range a, (W ^ j - 1) := ⟨_, rfl⟩
  have hS0 : constantCoeff S = 0 := by rw [h_arg_6805]; simp [hW]
  have local_valuation_transfer_of_variable_family : C (a : R) * x = (W ^ a - 1) - x * S := by
    rw [← geom_sum_mul W a, h_arg_6805, sum_sub_distrib, sum_const, card_range, h_arg_5451, map_natCast, nsmul_eq_mul,
      mul_one]
    ring
  have hsum : ∀ m n', m ≤ n' → coeff m (∑ k ∈ range n', C (coeff (k + 1) E) * (X * W) ^ (k + 1)) =
      coeff m (∑ k ∈ range m, C (coeff (k + 1) E) * (X * W) ^ (k + 1)) := by
    intro m n' hn'
    rw [map_sum, map_sum]
    symm
    apply sum_subset (range_subset_range.mpr hn')
    intro k _ hk'
    rw [coeff_C_mul, coeff_pow_x_mul_eq_zero W (by simp at hk'; omega), mul_zero]
  have h_le_1122 : ∀ n, ∀ m ≤ n + 1, coeff m x =
      coeff m (C t * (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S)) := by
    intro n m hm
    have hG : coeff m (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) = coeff m (W ^ a - 1) := by
      rw [hsum m (n + 1) hm, map_sub, heq m, sum_range_succ', pow_zero, mul_one, he0, map_one, map_add, add_sub_cancel_right]
    have h_loc_7666 := congrArg (coeff m) local_valuation_transfer_of_variable_family
    rw [coeff_C_mul, map_sub] at h_loc_7666
    rw [coeff_C_mul, map_sub, hG, ← h_loc_7666, ← mul_assoc, mul_comm t, hat, one_mul]
  have key : ∀ n, triple_coordinate_term ν r n x ≤ η := by
    intro n
    induction n with
    | zero =>
      rw [triple_coordinate_term, sum_range_one, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hx0, map_zero]
      exact hlt_103.le
    | succ n ih =>
      have h_mem_119 : triple_coordinate_term ν r n W ≤ 2 := by
        have h1 := triple_coordinate_term_subadditive (ν := ν) hr0.le n 1 x
        rw [show (1 : PowerSeries R) + x = W by rw [h_arg_5451]; ring] at h1
        have h2 := truncated_norm_one_le (ν := ν) (r := r) hν n
        linarith
      have hSn : triple_coordinate_term ν r n S ≤ 1 / (2 * T) := by
        have h1 := series_bound_sum_le (ν := ν) hr0.le n (range a) (fun j => W ^ j - 1)
        have h2 : ∀ j ∈ range a, triple_coordinate_term ν r n (W ^ j - 1) ≤ 2 * a * η := by
          intro j hj
          have h3 := truncated_norm_pow_sub_one_le (ν := ν) hr0.le n (p := W) (x := η) (by rw [← h_arg_5451]; exact ih) j
          have ten_101 : (1 + η) ^ j ≤ (1 + η) ^ a := pow_le_pow_right₀ (by linarith) (mem_range.mp hj).le
          have hb := one_add_pow_le_linear_1 hlt_103.le a h_le_1731
          linarith
        calc triple_coordinate_term ν r n S ≤ ∑ j ∈ range a, triple_coordinate_term ν r n (W ^ j - 1) := by rw [h_arg_6805]; exact h1
          _ ≤ ∑ j ∈ range a, 2 * a * η := sum_le_sum h2
          _ = a * (2 * a * η) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ = 1 / (2 * T) := by rw [h_arg_1263]; field_simp; ring
      have hxS : triple_coordinate_term ν r (n + 1) (x * S) ≤ η * (1 / (2 * T)) :=
        (truncated_norm_mul_le_2 (ν := ν) hr0.le n hx0 hS0).trans
          (mul_le_mul ih hSn (triple_coordinate_term_nonneg (ν := ν) hr0.le n S) hlt_103.le)
      have h_le_7775 : triple_coordinate_term ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) ≤
          4 * M * B * r := by
        calc _ ≤ ∑ k ∈ range (n + 1), triple_coordinate_term ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1)) :=
              series_bound_sum_le (ν := ν) hr0.le _ _ _
          _ ≤ ∑ k ∈ range (n + 1), M * (2 * B * r) ^ (k + 1) := by
              apply sum_le_sum
              intro k _
              have h1 := series_bound_const_mul_le (ν := ν) hr0.le (n + 1) (coeff (k + 1) E) ((X * W) ^ (k + 1))
              have h2 := truncated_norm_succ_x_pow_mul_le (ν := ν) hr0.le n (j := k + 1) (by omega) (W ^ (k + 1))
              rw [← mul_pow] at h2
              have h3 := series_bound_pow_le (ν := ν) hν hr0.le n (k + 1) W
              have h4 : triple_coordinate_term ν r n W ^ (k + 1) ≤ 2 ^ (k + 1) :=
                pow_le_pow_left₀ (triple_coordinate_term_nonneg (ν := ν) hr0.le n W) h_mem_119 _
              have abv_100 : 0 ≤ triple_coordinate_term ν r (n + 1) ((X * W) ^ (k + 1)) := triple_coordinate_term_nonneg (ν := ν) hr0.le _ _
              calc triple_coordinate_term ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1))
                  ≤ ν (coeff (k + 1) E) * triple_coordinate_term ν r (n + 1) ((X * W) ^ (k + 1)) := h1
                _ ≤ (M * B ^ (k + 1)) * (r ^ (k + 1) * 2 ^ (k + 1)) :=
                    mul_le_mul (hE (k + 1))
                      (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (pow_nonneg hr0.le _))) abv_100
                      (by positivity)
                _ = M * (2 * B * r) ^ (k + 1) := by ring
          _ = M * ∑ k ∈ range (n + 1), (2 * B * r) ^ (k + 1) := by rw [mul_sum]
          _ ≤ M * (2 * (2 * B * r)) :=
              mul_le_mul_of_nonneg_left (geometric_tail_sum_le (by positivity) h_le_5262 _) first_period_eq.le
          _ = 4 * M * B * r := by ring
      have exists_square_parameter_configuration : triple_coordinate_term ν r (n + 1) x ≤ T * (4 * M * B * r + η * (1 / (2 * T))) := by
        rw [truncated_norm_congr (ν := ν) (h_le_1122 n)]
        calc _ ≤ ν t * triple_coordinate_term ν r (n + 1)
                (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S) :=
              series_bound_const_mul_le (ν := ν) hr0.le _ _ _
          _ ≤ T * (triple_coordinate_term ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) +
                triple_coordinate_term ν r (n + 1) (x * S)) :=
              mul_le_mul hT (series_bound_sub_le (ν := ν) hr0.le _ _ _) (triple_coordinate_term_nonneg (ν := ν) hr0.le _ _) adj_101.le
          _ ≤ T * (4 * M * B * r + η * (1 / (2 * T))) :=
              mul_le_mul_of_nonneg_left (add_le_add h_le_7775 hxS) adj_101.le
      have com_102 : T * (4 * M * B * r + η * (1 / (2 * T))) = η := by
        rw [h_arg_1849, h_arg_1263]; field_simp; ring
      linarith
  rw [← h_arg_1849, ← h_arg_5451]
  exact (key N).trans h_loc_13417

end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.polynomial_degree_bound_condition_1
