import P.NumberFieldPolynomialProperty_M87160

section

noncomputable section
namespace ExplicitBounds_1.ArithmeticGrowth

theorem polynomial_weight_nonneg (k s j : ℕ) : 0 ≤ polynomial_weight_1 k s j := by
  unfold polynomial_weight_1 poly_growth_constant degree_constant_3
  split_ifs <;> positivity

private theorem polynomial_weight_eq {k s j : ℕ} (hj : j ≠ 0) :
    polynomial_weight_1 k s j = 1 / (4 * poly_growth_constant k) * (degree_constant_3 k / (k : ℝ) ^ 2) ^ (s - j) := by
  simp only [polynomial_weight_1, hj, ↓reduceIte]

theorem degree_constant_nonneg (k : ℕ) : 0 ≤ degree_constant_3 k := by
  unfold degree_constant_3; positivity

theorem degree_constant_pos {k : ℕ} (hk : 1 ≤ k) : 0 < degree_constant_3 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold degree_constant_3; positivity

section PrimeFamilyCompatibility
variable {ι κ φ : Type} {n s k : ℕ}

theorem finite_ball_iteration_bound_le (hn : 0 < n) (l : PrimeFamilyCompatibility ι κ φ s) : finite_ball_iteration_bound ι κ φ n s l ≤ n := by
  unfold finite_ball_iteration_bound; split <;> omega

end PrimeFamilyCompatibility

section ModelLiftingPrinciples
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem poly_growth_constant_pos : 0 < poly_growth_constant k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold poly_growth_constant; positivity

theorem degree_ratio_bounds :
    0 < degree_constant_3 k / (k : ℝ) ^ 2 ∧ degree_constant_3 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold degree_constant_3
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem polynomial_weight_succ_pos (j : ℕ) : 0 < polynomial_weight_1 k s (j + 1) := by
  have := poly_growth_constant_pos hk
  have := (degree_ratio_bounds hk).1
  rw [polynomial_weight_eq j.succ_ne_zero]
  positivity

theorem twelve_mul_weight_le_succ {j : ℕ} (hj : j < s) : 12 * polynomial_weight_1 k s j ≤ polynomial_weight_1 k s (j + 1) := by
  rcases j with _ | j
  · simpa [polynomial_weight_1] using (polynomial_weight_succ_pos (s := s) hk 0).le
  have e : polynomial_weight_1 k s (j + 1) =
      polynomial_weight_1 k s (j + 1 + 1) * (degree_constant_3 k / (k : ℝ) ^ 2) := by
    rw [polynomial_weight_eq j.succ_ne_zero, polynomial_weight_eq (j + 1).succ_ne_zero,
      show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (degree_ratio_bounds hk).2
    (polynomial_weight_succ_pos (s := s) hk (j + 1)).le
  linarith

theorem sum_weights_le_twice_last {j : ℕ} (hj : j ≤ s) :
    ∑ i ∈ Finset.range j, polynomial_weight_1 k s (i + 1) ≤ 2 * polynomial_weight_1 k s j := by
  induction j with
  | zero => simp [polynomial_weight_1]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), twelve_mul_weight_le_succ hk (show j < s by omega), polynomial_weight_nonneg k s j]

theorem growth_mul_weight_le_quarter (j : ℕ) : poly_growth_constant k * polynomial_weight_1 k s j ≤ 1 / 4 := by
  have hq := poly_growth_constant_pos hk
  obtain ⟨h0, h12⟩ := degree_ratio_bounds hk
  rw [polynomial_weight_1]
  split_ifs
  · norm_num
  · have h1 : (degree_constant_3 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : poly_growth_constant k / (4 * poly_growth_constant k) = 1 / 4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith

theorem real_place_factor_eq : real_place_factor_1 k s = polynomial_weight_1 k s 1 * (degree_constant_3 k / (k : ℝ) ^ 2) / 20 := by
  rw [real_place_factor_1]; ring

theorem real_place_factor_pos_2 : 0 < real_place_factor_1 k s := by
  have := polynomial_weight_succ_pos (s := s) hk 0
  have := (degree_ratio_bounds hk).1
  rw [real_place_factor_eq hk]; positivity

theorem real_place_factor_mul_le_weight {j : ℕ} (hj : j < s) :
    240 * real_place_factor_1 k s ≤ polynomial_weight_1 k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (degree_ratio_bounds hk).2
      (polynomial_weight_succ_pos (s := s) hk 0).le
    rw [real_place_factor_eq hk]
    linarith
  | succ j ih =>
    linarith [ih (by omega), twelve_mul_weight_le_succ hk hj, polynomial_weight_succ_pos (s := s) hk j]

omit hk in
theorem weight_tail_eq_succ_add {j : ℕ} (hj : j < s) :
    filtration_exponent k s j = filtration_exponent k s (j + 1) + poly_growth_constant k * polynomial_weight_1 k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [filtration_exponent, filtration_exponent, e, Finset.sum_insert (by simp)]
  ring

theorem weight_tail_antitone {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : filtration_exponent k s j ≤ filtration_exponent k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := weight_tail_eq_succ_add (k := k) (show j < s by omega)
    have := mul_pos (poly_growth_constant_pos hk) (polynomial_weight_succ_pos (s := s) hk j)
    linarith [ih (by omega)]

theorem weight_tail_le_two_thirds (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : filtration_exponent k s j ≤ 2 / 3 := by
  refine (weight_tail_antitone hk j.zero_le hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, polynomial_weight_1 k s i =
      ∑ i ∈ Finset.range s, polynomial_weight_1 k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (polynomial_weight_1 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (sum_weights_le_twice_last (s := s) hk le_rfl) (poly_growth_constant_pos hk).le
  have h5 : 1 ≤ poly_growth_constant k := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold poly_growth_constant; nlinarith
  have abv_100 := le_mul_of_one_le_left (polynomial_weight_succ_pos (s := s) hk 0).le h5
  rw [filtration_exponent, e]
  linarith [growth_mul_weight_le_quarter (s := s) hk s, growth_mul_weight_le_quarter (s := s) hk 1,
    real_place_factor_mul_le_weight hk hs]

theorem auxiliary_index_step_le {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    coefficient_growth_factor_1 k s j + 2 * real_place_factor_1 k s ≤ coefficient_growth_factor_1 k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (real_place_factor_pos_2 (s := s) hk).le
  unfold coefficient_growth_factor_1
  linarith

end ModelLiftingPrinciples

end ExplicitBounds_1.ArithmeticGrowth
