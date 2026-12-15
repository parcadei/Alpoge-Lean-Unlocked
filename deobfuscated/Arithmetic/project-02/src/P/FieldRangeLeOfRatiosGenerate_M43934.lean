import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace exists_height_one_bound

def finsum_over_fiber_eq_base_add_ite (u v : ℚ) : ℚ := 3 * u ^ 2 / (2 * v)

def homogeneous_span_bound_of_nullstellensatz (p : ℚ × ℚ) : ℚ × ℚ :=
  (finsum_over_fiber_eq_base_add_ite p.1 p.2 ^ 2 - 2 * p.1, finsum_over_fiber_eq_base_add_ite p.1 p.2 * (p.1 - (finsum_over_fiber_eq_base_add_ite p.1 p.2 ^ 2 - 2 * p.1)) - p.2)

def field_range_le_of_ratios_generate : ℕ → ℚ × ℚ
  | 0 => (129 / 100, -383 / 1000)
  | k + 1 => homogeneous_span_bound_of_nullstellensatz (field_range_le_of_ratios_generate k)

lemma matrix_valuation_mul_map {u v : ℚ} (wed_100 : v ≠ 0) : finsum_over_fiber_eq_base_add_ite u v * (2 * v) = 3 * u ^ 2 := by
  unfold finsum_over_fiber_eq_base_add_ite; field_simp

lemma mordell_curve_equation {u v : ℚ} (wed_100 : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) :
    (homogeneous_span_bound_of_nullstellensatz (u, v)).2 ^ 2 = (homogeneous_span_bound_of_nullstellensatz (u, v)).1 ^ 3 - 2 := by
  have h2 := matrix_valuation_mul_map (u := u) wed_100
  simp only [homogeneous_span_bound_of_nullstellensatz]
  linear_combination h + (finsum_over_fiber_eq_base_add_ite u v ^ 2 - 3 * u) * h2

lemma double_point_fst_eq {u v : ℚ} (wed_100 : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) :
    (homogeneous_span_bound_of_nullstellensatz (u, v)).1 = (u ^ 4 + 16 * u) / (4 * v ^ 2) := by
  have h2 := matrix_valuation_mul_map (u := u) wed_100
  simp only [homogeneous_span_bound_of_nullstellensatz]
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 wed_100))]
  linear_combination (2 * finsum_over_fiber_eq_base_add_ite u v * v + 3 * u ^ 2) * h2 - 8 * u * h

lemma valuation_two_and_nat_eq_one_of_mul : padicValRat 2 (2 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by norm_num)

lemma padic_val_rat_two_pow (k : ℕ) : padicValRat 2 ((2 : ℚ) ^ k) = k := by
  rw [padicValRat.pow, valuation_two_and_nat_eq_one_of_mul, mul_one]

lemma padic_val_two_of_odd (n : ℕ) (hn : ¬ 2 ∣ n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [← padicValRat_of_nat, padicValNat.eq_zero_of_not_dvd hn, Nat.cast_zero]

lemma has_value_at_add {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) (h : padicValRat 2 q < padicValRat 2 r) :
    q + r ≠ 0 ∧ padicValRat 2 (q + r) = padicValRat 2 q := by
  have hs : q + r ≠ 0 := by
    intro h0
    have e : r = -q := by linear_combination h0
    rw [e, padicValRat.neg] at h
    exact lt_irrefl _ h
  exact ⟨hs, padicValRat.add_eq_of_lt hs hq hr h⟩

lemma padic_val_first_coordinate {u v : ℚ} (wed_100 : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) {n : ℤ} (hn : n < 0)
    (hu : padicValRat 2 u = n) : padicValRat 2 (homogeneous_span_bound_of_nullstellensatz (u, v)).1 = n - 2 := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp at hu
    omega
  have h_loc_7607 : (16 : ℚ) = 2 ^ 4 := by norm_num
  have finite_prime_condition_of_max_valuation_diff : (4 : ℚ) = 2 ^ 2 := by norm_num
  have polynomial_span_condition_holds : padicValRat 2 (v ^ 2) = 3 * n := by
    have a := has_value_at_add (q := u ^ 3) (r := -2) (pow_ne_zero 3 u0) (by norm_num)
      (by rw [padicValRat.pow, hu, padicValRat.neg, valuation_two_and_nat_eq_one_of_mul]; push_cast; omega)
    rw [h, sub_eq_add_neg, a.2, padicValRat.pow, hu]
    push_cast; ring
  have hs := has_value_at_add (q := u ^ 4) (r := 16 * u) (pow_ne_zero 4 u0) (mul_ne_zero (by norm_num) u0)
    (by rw [padicValRat.pow, padicValRat.mul (by norm_num) u0, hu, h_loc_7607, padic_val_rat_two_pow]
        push_cast; omega)
  rw [double_point_fst_eq wed_100 h, padicValRat.div hs.1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 wed_100)), hs.2,
    padicValRat.mul (by norm_num) (pow_ne_zero 2 wed_100), polynomial_span_condition_holds, padicValRat.pow, hu, finite_prime_condition_of_max_valuation_diff, padic_val_rat_two_pow]
  push_cast; ring

lemma double_point_snd_ne_zero_of_negative_valuation {u v : ℚ} (wed_100 : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) {n : ℤ} (hn : n < 0)
    (hu : padicValRat 2 u = n) : (homogeneous_span_bound_of_nullstellensatz (u, v)).2 ≠ 0 := by
  intro h0
  have hc := mordell_curve_equation wed_100 h
  rw [h0] at hc
  have h3 : (homogeneous_span_bound_of_nullstellensatz (u, v)).1 ^ 3 = 2 := by linear_combination -hc
  have := congrArg (padicValRat 2) h3
  rw [padicValRat.pow, padic_val_first_coordinate wed_100 h hn hu, valuation_two_and_nat_eq_one_of_mul] at this
  push_cast at this
  omega

lemma cubic_relation_and_two_adic_order (k : ℕ) : (field_range_le_of_ratios_generate k).2 ≠ 0 ∧ (field_range_le_of_ratios_generate k).2 ^ 2 = (field_range_le_of_ratios_generate k).1 ^ 3 - 2 ∧
    padicValRat 2 (field_range_le_of_ratios_generate k).1 = -2 - 2 * k := by
  induction k with
  | zero =>
    refine ⟨by norm_num [field_range_le_of_ratios_generate], by norm_num [field_range_le_of_ratios_generate], ?_⟩
    have e : (field_range_le_of_ratios_generate 0).1 = ((129 : ℕ) : ℚ) / ((25 : ℕ) : ℚ) / 2 ^ 2 := by norm_num [field_range_le_of_ratios_generate]
    rw [e, padicValRat.div (by norm_num) (by norm_num), padicValRat.div (by norm_num) (by norm_num),
      padic_val_two_of_odd 129 (by norm_num), padic_val_two_of_odd 25 (by norm_num), padic_val_rat_two_pow]
    norm_num
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hn : (-2 - 2 * (k : ℤ)) < 0 := by omega
    have e : field_range_le_of_ratios_generate (k + 1) = homogeneous_span_bound_of_nullstellensatz ((field_range_le_of_ratios_generate k).1, (field_range_le_of_ratios_generate k).2) := rfl
    rw [e]
    refine ⟨double_point_snd_ne_zero_of_negative_valuation h1 h2 hn h3, mordell_curve_equation h1 h2, ?_⟩
    rw [padic_val_first_coordinate h1 h2 hn h3]
    push_cast; ring

lemma two_pow_le_den_of_padic_val {q : ℚ} {m : ℕ} (h : padicValRat 2 q = -(m : ℤ)) : 2 ^ m ≤ q.den := by
  have hd : padicValRat 2 q = padicValInt 2 q.num - padicValNat 2 q.den := rfl
  have hm : m ≤ padicValNat 2 q.den := by
    have : (0 : ℤ) ≤ padicValInt 2 q.num := Nat.cast_nonneg _
    omega
  exact (Nat.pow_le_pow_right (by norm_num) hm).trans (Nat.le_of_dvd q.den_pos pow_padicValNat_dvd)

lemma log_den_le_log_height (q : ℚ) : Real.log q.den ≤ logHeight₁ q := by
  rw [Rat.logHeight₁_eq_log_max]
  exact Real.log_le_log (by exact_mod_cast q.den_pos) (by exact_mod_cast le_max_right _ _)

lemma is_square_den_of_mordell_equation {u v : ℚ} (h : v ^ 2 = u ^ 3 - 2) : IsSquare u.den := by
  have e : v.den ^ 2 = u.den ^ 3 := by
    have := congrArg Rat.den h
    rwa [Rat.den_pow, Rat.sub_ofNat_den, Rat.den_pow] at this
  have hd : u.den ∣ v.den := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, e]
    exact Dvd.intro u.den (by ring)
  obtain ⟨r, hr⟩ := hd
  refine ⟨r, ?_⟩
  have hpos := u.den_pos
  have : u.den ^ 2 * u.den = u.den ^ 2 * (r * r) := by
    calc u.den ^ 2 * u.den = u.den ^ 3 := by ring
      _ = (u.den * r) ^ 2 := by rw [← hr, e]
      _ = u.den ^ 2 * (r * r) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma exists_prime_over_discriminant_divisor (M : ℝ) : ∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧
    M ≤ logHeight₁ u := by
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_ge (M / Real.log 2)
  obtain ⟨h1, h2, h3⟩ := cubic_relation_and_two_adic_order k
  refine ⟨_, _, h1, h2, is_square_den_of_mordell_equation h2, ?_⟩
  have hm : padicValRat 2 (field_range_le_of_ratios_generate k).1 = -((2 * k + 2 : ℕ) : ℤ) := by rw [h3]; push_cast; ring
  have hd := two_pow_le_den_of_padic_val hm
  calc M ≤ k * Real.log 2 := by rwa [div_le_iff₀ exc_100] at hk
    _ ≤ ((2 * k + 2 : ℕ) : ℝ) * Real.log 2 := by
        gcongr
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    _ = Real.log ((2 : ℝ) ^ (2 * k + 2)) := by rw [Real.log_pow]
    _ ≤ Real.log ((field_range_le_of_ratios_generate k).1.den) := Real.log_le_log (by positivity) (by exact_mod_cast hd)
    _ ≤ _ := log_den_le_log_height _

lemma quartic_eval_mul_pow_eq_cubic {u : ℚ} (hu : u ≠ 3) :
    aeval ((u - 3)⁻¹ - 1) theta_quartic_addition_formula * (u - 3) ^ 4 = u ^ 3 - 2 := by
  have hs : u - 3 ≠ 0 := sub_ne_zero.mpr hu
  simp only [theta_quartic_addition_formula, map_add, map_mul, map_pow, aeval_X, map_ofNat]
  field_simp
  ring

end exists_height_one_bound

theorem exists_height_one_bound : number_field_place_condition := by
  intro M
  refine ⟨exists_height_one_bound.exists_prime_over_discriminant_divisor M, ?_⟩
  set T : ℝ := (totalWeight ℚ : ℝ) * Real.log 2 with hT
  have adj_101 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  obtain ⟨u, v, wed_100, h, -, hM⟩ :=
    exists_height_one_bound.exists_prime_over_discriminant_divisor (max M 0 + 2 * T + logHeight₁ (3 : ℚ) + 1)
  have hu : u ≠ 3 := by
    rintro rfl
    linarith [le_max_right M 0]
  have hs : u - 3 ≠ 0 := sub_ne_zero.mpr hu
  refine ⟨(u - 3)⁻¹ - 1, v / (u - 3) ^ 2, div_ne_zero wed_100 (pow_ne_zero 2 hs), ?_, ?_⟩
  · have key := exists_height_one_bound.quartic_eval_mul_pow_eq_cubic hu
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hs)), h, ← key]
    ring
  · have a1 := logHeight₁_add_le (u - 3) (3 : ℚ)
    have a2 := logHeight₁_add_le ((u - 3)⁻¹ - 1) (1 : ℚ)
    rw [sub_add_cancel] at a1 a2
    rw [logHeight₁_inv, logHeight₁_one] at a2
    linarith [le_max_left M 0]

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
