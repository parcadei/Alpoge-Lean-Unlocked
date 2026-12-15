module
public import P.PrimeDegreeCutoff_M24121

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real WeierstrassCurve

private theorem weierstrass_height_pos (A B : ℤ) : 0 < weierstrass_height_1 A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

private theorem equation_of_nonsingular {A B : ℤ} {x y : ℚ}
    (h : (curve_of_invariants A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simpa [curve_of_invariants] using h1

private theorem nsmul_ne_zero_of_infinite_order {A B : ℤ} {P : weierstrass_model A B}
    (hP : ¬ IsOfFinAddOrder P) {k : ℕ} (hk : 0 < k) : k • P ≠ 0 := fun h =>
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, h⟩)

private theorem x_denominator_ne_zero {A B : ℤ} {Q : weierstrass_model A B} (hQ : Q ≠ 0) : x_denominator Q ≠ 0 := by
  cases Q with
  | zero => exact (hQ Affine.Point.zero_def).elim
  | some x y h => exact x.den_pos.ne'

private theorem log_x_denominator_le_naive_height {A B : ℤ} (Q : weierstrass_model A B) :
    Real.log (x_denominator Q) ≤ Q.naiveHeight := by
  cases Q with
  | zero => simp [x_denominator, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep]
  | some x y h =>
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Rat.logHeight₁_eq_log_max]
    simp only [x_denominator, Matrix.cons_val_zero]
    exact Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right _ _)

private theorem binary_map_height_nsmul (hQ : weierstrass_polynomial_condition_3) {A B : ℤ} (hd : weierstrass_invariant A B ≠ 0)
    (P : weierstrass_model A B) (k : ℕ) : binary_map_height (k • P) = (k : ℝ) ^ 2 * binary_map_height P := by
  have h := hQ A B hd P k
  rwa [natCast_zsmul, Int.cast_natCast] at h

private theorem point_height_of_coordinate_bound {C₂ : ℝ}
    (hC₂ : ∀ A B : ℤ, weierstrass_invariant A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - 1 / 16) * Height.logHeight₁ x ≤ Real.log (naturalRadical_1 x.den) + C₂ * weierstrass_height_1 A B)
    {A B : ℤ} (hd : weierstrass_invariant A B ≠ 0) {Q : weierstrass_model A B} (hQ : 2 • Q ≠ 0) :
    7 / 16 * Q.naiveHeight ≤ Real.log (naturalRadical_1 (x_denominator Q)) + C₂ * weierstrass_height_1 A B := by
  cases Q with
  | zero => exact (hQ (by rw [Affine.Point.zero_def]; exact smul_zero _)).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      rintro rfl
      apply hQ
      have hneg : -(Affine.Point.some _ _ h) = Affine.Point.some _ _ h := by
        rw [Affine.Point.neg_some]
        simp [Affine.negY, curve_of_invariants]
      rw [two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    have hb := hC₂ A B hd x y hy (equation_of_nonsingular h)
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp only [x_denominator, Matrix.cons_val_zero]
    linarith

private theorem twice_log_radical_le_sum_log {D : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ l ∈ s, f l ≠ 0)
    (h : naturalRadical_1 D ^ 2 ∣ ∏ l ∈ s, f l) :
    2 * Real.log (naturalRadical_1 D) ≤ ∑ l ∈ s, Real.log (f l) := by
  have height_bound_prod : ∏ l ∈ s, f l ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero height_bound_prod) h
  have h_loc_1568 : 0 < naturalRadical_1 D := by
    unfold naturalRadical_1
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h_loc_7723 : (0 : ℝ) < naturalRadical_1 D := by exact_mod_cast h_loc_1568
  calc 2 * Real.log (naturalRadical_1 D) = Real.log ((naturalRadical_1 D : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
    _ ≤ Real.log (∏ l ∈ s, (f l : ℝ)) :=
        Real.log_le_log (pow_pos h_loc_7723 2) (by exact_mod_cast hle)
    _ = ∑ l ∈ s, Real.log (f l) :=
        Real.log_prod (fun l hl => by exact_mod_cast hf l hl)

private theorem log_base_two_le_self {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n ≤ n := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (by omega)), Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem quadratic_height_comparison {c C₁ C₂ J h x H R k S : ℝ} (hc : 0 < c) (blo_104 : 0 < J)
    (hx : 1 ≤ x) (h_loc_7048 : c * J ≤ h) (hS : S ≤ 3 / 4) (hk : k ≤ x) (matrix_comparison_of_local_data : 0 ≤ k)
    (hL : 7 / 16 * H ≤ R + C₂ * J) (hH : x ^ 2 * h - C₁ * J ≤ H)
    (hU : 2 * R ≤ x ^ 2 * h * S + k * (C₁ * J)) :
    x ^ 2 ≤ (8 / c * (2 * |C₁| + 2 * |C₂|) + 1) * (1 + x) := by
  have hh : 0 ≤ h := (mul_pos hc blo_104).le.trans h_loc_7048
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : x ^ 2 * h * S ≤ x ^ 2 * h * (3 / 4) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hx2 hh)
  have h_le_184 : C₁ * J ≤ |C₁| * J := mul_le_mul_of_nonneg_right (le_abs_self C₁) blo_104.le
  have h_le_3846 : C₂ * J ≤ |C₂| * J := mul_le_mul_of_nonneg_right (le_abs_self C₂) blo_104.le
  have h_le_5242 : -(C₁ * J) ≤ |C₁| * J := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs C₁) blo_104.le
    linarith
  have h2 : k * (C₁ * J) ≤ x * (|C₁| * J) :=
    (mul_le_mul_of_nonneg_left h_le_184 matrix_comparison_of_local_data).trans
      (mul_le_mul_of_nonneg_right hk (mul_nonneg (abs_nonneg _) blo_104.le))
  have h3 : x ^ 2 * (c * J) ≤ x ^ 2 * h := mul_le_mul_of_nonneg_left h_loc_7048 hx2
  have h4 : x ^ 2 * c * J ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) * J := by nlinarith
  have h5 : x ^ 2 * c ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) := le_of_mul_le_mul_right h4 blo_104
  have abv_100 : x ^ 2 ≤ 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h7 : |C₁| * x + |C₁| + 2 * |C₂| ≤ (2 * |C₁| + 2 * |C₂|) * (1 + x) := by
    nlinarith [abs_nonneg C₁, abs_nonneg C₂]
  have h_loc_9582 : 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) ≤ 8 / c * ((2 * |C₁| + 2 * |C₂|) * (1 + x)) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  nlinarith

private theorem le_two_mul_of_sq_le {K x : ℝ} (hx : 1 ≤ x) (h : x ^ 2 ≤ K * (1 + x)) :
    x ≤ 2 * K := by
  have hK : 0 < K := by nlinarith
  have h1 : K * (1 + x) ≤ K * (2 * x) := mul_le_mul_of_nonneg_left (by linarith) hK.le
  nlinarith

private theorem weierstrass_constant_bound (D E : ℕ) :
    8 / (1 / (D : ℝ)) * (2 * |(weierstrass_bound : ℝ)| + 2 * |(E : ℝ) + 2|) + 1 =
      ((8 * D * (2 * E + 20) + 1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  simp only [weierstrass_bound, div_div_eq_mul_div, div_one]
  push_cast
  ring

theorem weierstrass_prime_estimate_5 : uniform_prime_polynomial_bound_1 := by
  intro D E hH hC₁ hC₂ h_arg_5165 h_arg_1151 h_arg_9440
  obtain ⟨hc, h_arg_6876⟩ := h_arg_9440
  intro A B hd hr P hP n hn
  have hn2 : 2 ≤ n := by
    have h := hn
    generalize 8 * D * (2 * E + 20) + 1 = X at h
    omega
  by_contra eva_108
  push Not at eva_108
  have height_ratio_le := h_arg_5165 A B hd P hP n hn2 eva_108
  have blo_104 := weierstrass_height_pos A B
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2n : 2 • (n • P) ≠ 0 := by
    rw [smul_smul]
    exact nsmul_ne_zero_of_infinite_order hP (by omega)
  have hL := point_height_of_coordinate_bound hC₂ hd h2n
  have h_le_6175 : (n : ℝ) ^ 2 * binary_map_height P - (weierstrass_bound : ℝ) * weierstrass_height_1 A B ≤
      (n • P).naiveHeight := by
    have := (abs_le.mp (hC₁ A B hd (n • P))).2
    rw [binary_map_height_nsmul hH.2.1 hd] at this
    linarith
  have hnz : ∀ l ∈ n.primeFactors, x_denominator ((n / l) • P) ≠ 0 := fun l hl =>
    x_denominator_ne_zero (nsmul_ne_zero_of_infinite_order hP
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hl))
        (Nat.prime_of_mem_primeFactors hl).pos))
  have dedekind_valuation := twice_log_radical_le_sum_log hnz height_ratio_le
  have double_le_scaled_pow : ∑ l ∈ n.primeFactors, Real.log (x_denominator ((n / l) • P)) ≤
      ∑ l ∈ n.primeFactors, ((n : ℝ) ^ 2 * binary_map_height P * (1 / (l : ℝ) ^ 2) +
        (weierstrass_bound : ℝ) * weierstrass_height_1 A B) := by
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Nat.prime_of_mem_primeFactors hl
    have hdvd := Nat.dvd_of_mem_primeFactors hl
    have height_linear_forms_le := (abs_le.mp (hC₁ A B hd ((n / l) • P))).1
    rw [binary_map_height_nsmul hH.2.1 hd, Nat.cast_div hdvd (by exact_mod_cast hl'.ne_zero)] at height_linear_forms_le
    have exh_100 := log_x_denominator_le_naive_height ((n / l) • P)
    have hlo_200 : (l : ℝ) ≠ 0 := by exact_mod_cast hl'.ne_zero
    have heq : ((n : ℝ) / l) ^ 2 * binary_map_height P =
        (n : ℝ) ^ 2 * binary_map_height P * (1 / (l : ℝ) ^ 2) := by
      field_simp
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at double_le_scaled_pow
  obtain ⟨hS, hcard⟩ := h_arg_1151 n (by omega)
  have h_le_1754 : (n.primeFactors.card : ℝ) ≤ n := hcard.trans (log_base_two_le_self (by omega))
  have hbound := quadratic_height_comparison hc blo_104 hx1 (h_arg_6876 A B hd hr P hP) hS h_le_1754
    (Nat.cast_nonneg _) hL h_le_6175 (dedekind_valuation.trans double_le_scaled_pow)
  have hle := le_two_mul_of_sq_le hx1 hbound
  rw [weierstrass_constant_bound] at hle
  have hnR : ((2 * (8 * D * (2 * E + 20) + 1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hle hnR
  linarith

end Corollaries_1
