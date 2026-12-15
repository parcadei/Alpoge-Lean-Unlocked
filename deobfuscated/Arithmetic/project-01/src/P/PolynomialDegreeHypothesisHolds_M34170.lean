import P.EncodingSizeBounds_M89925
import P.DifferentialExtensionConditionHolds_M02278

open scoped BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1

theorem lift_factorial_bounds (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

theorem sq_le_twice_pow_two : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | k + 4 => by
    have ih := sq_le_twice_pow_two (k + 3)
    rw [pow_succ]
    nlinarith

theorem quadratic_exponential_lt_double_exponential (k a b : ℕ) (hk : 1 ≤ k) (ha : a ≤ 1024 * (2 ^ k) ^ 3)
    (hb : b ≤ 1024 * (2 ^ k) ^ 6) : a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4) := by
  have exists_norm_reduction : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h_le_515 := sq_le_twice_pow_two k
  have hP : 3 ^ (k * k) ≤ 2 ^ (4 * 2 ^ k) := by
    calc 3 ^ (k * k) ≤ 4 ^ (k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (k * k)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_le_4175 : (2 ^ k) ^ 3 ≤ 2 ^ (4 * 2 ^ k) := by
    calc (2 ^ k) ^ 3 ≤ (2 ^ 2 ^ k) ^ 3 := Nat.pow_le_pow_left (lift_factorial_bounds _).le _
      _ = 2 ^ (2 ^ k * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY : 256 ≤ 2 ^ (4 * 2 ^ k) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ 2 ^ (k + 4) = (2 ^ (4 * 2 ^ k)) ^ 4 := by
    rw [← pow_mul]; congr 1; rw [pow_add]; ring
  rw [hL]
  set Y := 2 ^ (4 * 2 ^ k) with h_loc_21456
  set w := 2 ^ k with hw
  have h1 : a * 3 ^ (k * k) ≤ 1024 * Y ^ 2 := by
    calc a * 3 ^ (k * k) ≤ (1024 * w ^ 3) * Y := Nat.mul_le_mul ha hP
      _ ≤ (1024 * Y) * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h_le_4175) le_rfl
      _ = 1024 * Y ^ 2 := by ring
  have h2 : b ≤ 1024 * Y ^ 2 := by
    calc b ≤ 1024 * w ^ 6 := hb
      _ = 1024 * (w ^ 3) ^ 2 := by ring
      _ ≤ 1024 * Y ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h_le_4175 2)
  have h3 : 2048 * Y ^ 2 < Y ^ 4 := by
    have h4 : 65536 ≤ Y ^ 2 := by nlinarith
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]; nlinarith
  linarith

theorem complexity_factor_eq_reciprocal (k s : ℕ) (hk : 1 ≤ k) :
    period_point_functional k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : assemble_modular_levels k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold assemble_modular_levels; field_simp
  unfold period_point_functional tot_100 centralizer_commute_image
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold assemble_modular_levels
  push_cast
  field_simp
  ring

theorem polynomial_power_le_exponential (k s : ℕ) (hs : s ≤ k) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
  have hw := (lift_factorial_bounds k).le
  have h4 : k ^ 4 ≤ 2 ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h2 : k ^ 2 + k ≤ 2 ^ (2 * k + 1) := by
    have ha : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb : k ≤ 2 ^ (2 * k) := hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc k ^ 2 + k ≤ 2 * 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
  have h12 : 12 * k ^ 4 ≤ 2 ^ (4 * k + 4) := by
    calc 12 * k ^ 4 ≤ 16 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * k + 4) := by rw [pow_add]; ring
  have h_loc_17291 : (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ ((4 * k + 4) * k) := by
    rw [pow_mul]
    calc (12 * k ^ 4) ^ (s - 1) ≤ (2 ^ (4 * k + 4)) ^ (s - 1) := Nat.pow_le_pow_left h12 _
      _ ≤ (2 ^ (4 * k + 4)) ^ k := Nat.pow_le_pow_right (by positivity) (by omega)
  calc 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)
      ≤ 2 ^ 10 * 2 ^ (4 * k) * 2 ^ (2 * k + 1) * 2 ^ ((4 * k + 4) * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h4) h2) h_loc_17291
    _ = 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

theorem two_le_growth_factor (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem polynomial_size_bound_eq (k s : ℕ) (hk : 1 ≤ k) :
    polynomial_size_bound_5 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold polynomial_size_bound_5
  rw [complexity_factor_eq_reciprocal k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem chart_bound_le_two_pow (d n k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    chart_repr_eventually_eq_comp d n k s ≤ 2 ^ ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k)) := by
  have h1 : chart_repr_eventually_eq_comp d n k s ≤ quadratic_update_recursive_bound (k * k) (polynomial_size_bound_5 k s) :=
    differential_extension_condition_holds.1 (n * d) (k * k) (polynomial_size_bound_5 k s) (polynomial_size_bound_5 k s) (Nat.mul_le_mul hn hd) le_rfl
  have h2 := differential_extension_condition_holds.2 (k * k) (polynomial_size_bound_5 k s)
  have hX := polynomial_power_le_exponential k s hs
  have hw := (lift_factorial_bounds k).le
  have h3 : 8 * polynomial_size_bound_5 k s + 8 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) := by
    rw [polynomial_size_bound_eq k s hk]
    have hA : k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; exact Nat.mul_le_mul hw hX
    have h_le_5147 : 1 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := Nat.one_le_two_pow
    have hE : 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) = 16 * 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; ring
    omega
  calc chart_repr_eventually_eq_comp d n k s ≤ (8 * polynomial_size_bound_5 k s + 8) ^ 3 ^ (k * k) := h1.trans h2
    _ ≤ (2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4)) ^ 3 ^ (k * k) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]

theorem polynomial_weight_zero_lt_one (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : polynomial_weight k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  have hq : 0 < centralizer_commute_image k := by unfold centralizer_commute_image; positivity
  have twisted_real_part_cosine_bound : assemble_modular_levels k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold assemble_modular_levels; field_simp
  have hr0 : 0 ≤ assemble_modular_levels k / (k : ℝ) ^ 2 := by rw [twisted_real_part_cosine_bound]; positivity
  have h_le_8537 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : assemble_modular_levels k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [twisted_real_part_cosine_bound, div_le_one (by positivity)]; linarith
  have h_le_3296 : (k : ℝ) * (assemble_modular_levels k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [twisted_real_part_cosine_bound, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_loc_5629 : ∀ i ∈ Finset.Ioc 0 s,
      tot_100 k s i ≤ 1 / (4 * centralizer_commute_image k) * (assemble_modular_levels k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold tot_100
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, tot_100 k s i ≤ 1 / (4 * centralizer_commute_image k) * (k * (assemble_modular_levels k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum h_loc_5629).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have h_loc_3150 : period_point_functional k s ≤ 1 / 2 := by
    rw [complexity_factor_eq_reciprocal k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast two_le_growth_factor k s hk
  have hqs : centralizer_commute_image k * ∑ i ∈ Finset.Ioc 0 s, tot_100 k s i ≤ (k * (assemble_modular_levels k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ centralizer_commute_image k * (1 / (4 * centralizer_commute_image k) * (k * (assemble_modular_levels k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold polynomial_weight
  linarith

theorem degree_weight_le_two_pow (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    degree_weight_3 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * assemble_modular_levels k) = 4 * (k : ℝ) ^ 4 := by unfold assemble_modular_levels; field_simp; ring
  have hc : tot_100 k s 1 * assemble_modular_levels k = 20 * (k : ℝ) ^ 2 * period_point_functional k s := by unfold period_point_functional; field_simp
  have h_lt_565 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have := two_le_growth_factor k s hk
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  unfold degree_weight_3
  rw [he, hc, complexity_factor_eq_reciprocal k s hk]
  have h1 : (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) /
      (20 * (k : ℝ) ^ 2 * (1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ))) =
      (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) /
        (20 * (k : ℝ) ^ 2) := by
    field_simp
  rw [h1]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      2 ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
    rw [pow_add (2 : ℕ) ((4 * k + 3) * (k + 1))]
    refine Nat.mul_le_mul ?_ (polynomial_power_le_exponential k s hs)
    have hw := (lift_factorial_bounds k).le
    have h4 : 4 * k ^ 4 + 2 ≤ 2 ^ (4 * k + 3) := by
      have : k ^ 4 ≤ 2 ^ (4 * k) := by
        calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
          _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
      calc 4 * k ^ 4 + 2 ≤ 8 * 2 ^ (4 * k) := by omega
        _ = 2 ^ (4 * k + 3) := by rw [pow_add]; ring
    rw [pow_mul]
    calc (4 * k ^ 4 + 2) ^ (s + 1) ≤ (2 ^ (4 * k + 3)) ^ (s + 1) := Nat.pow_le_pow_left h4 _
      _ ≤ (2 ^ (4 * k + 3)) ^ (k + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast hN

theorem quadratic_lt_double_exponential (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 + 10 * k + 11 + 1 < 2 ^ 2 ^ (k + 4) := by
  have h_le_5332 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (lift_factorial_bounds k) 6
  have determinant_product_equations_of_fintype := Nat.zero_le (k ^ 2)
  have unit_equation_ratio_height_le := Nat.zero_le (k ^ 3)
  have four_tuple_coordinates := Nat.zero_le (k ^ 4)
  have h_loc_6351 := Nat.zero_le (k ^ 5)
  have h_le_5733 := Nat.zero_le (k ^ 6)
  have := quadratic_exponential_lt_double_exponential k 0 (4 * k ^ 2 + 10 * k + 11 + 1) hk (by simp) (by nlinarith)
  simpa using this

theorem degree_exponent_lt_double_exponential (k : ℕ) (hk : 1 ≤ k) : (4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k) < 2 ^ 2 ^ (k + 4) := by
  have h_le_5332 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (lift_factorial_bounds k) 6
  have determinant_product_equations_of_fintype := Nat.zero_le (k ^ 2)
  have unit_equation_ratio_height_le := Nat.zero_le (k ^ 3)
  have four_tuple_coordinates := Nat.zero_le (k ^ 4)
  have h_loc_6351 := Nat.zero_le (k ^ 5)
  have h_le_5733 := Nat.zero_le (k ^ 6)
  have := quadratic_exponential_lt_double_exponential k 0 ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k)) hk (by simp) (by nlinarith)
  simpa using this

theorem chart_exponent_lt_double_exponential (k : ℕ) (hk : 1 ≤ k) :
    (k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5) * 3 ^ (k * k) < 2 ^ 2 ^ (k + 4) := by
  have h_le_4175 : (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (lift_factorial_bounds k) 3
  have determinant_product_equations_of_fintype := Nat.zero_le (k ^ 2)
  have unit_equation_ratio_height_le := Nat.zero_le (k ^ 3)
  have := quadratic_exponential_lt_double_exponential k ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5)) 0 hk (by nlinarith) (by simp)
  simpa using this

theorem linear_add_pow_lt_double_exponential (k : ℕ) (hk : 1 ≤ k) : 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4) := by
  have hw := lift_factorial_bounds k
  have h_lt_382 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 6 := Nat.le_self_pow (by norm_num) _
  have := quadratic_exponential_lt_double_exponential k 0 (5 * k + 4 + 2 ^ (k + 4)) hk (by simp) (by rw [h_lt_382]; omega)
  simpa using this

theorem constant_size_cast_real (k : ℕ) : (constantSizeC_1 k : ℝ) = (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by simp [constantSizeC_1]

theorem weight_ratio_lt_half_transform_pow (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    degree_weight_3 k s s / constantSizeC_1 k < (period_point_functional k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) := by
  have hXD := polynomial_power_le_exponential k s hs
  have h_loc_3150 := complexity_factor_eq_reciprocal k s hk
  have E2 := degree_exponent_lt_double_exponential k hk
  have hθ : (1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) ≤ period_point_functional k s / 2 := by
    rw [h_loc_3150, pow_succ, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
      exact_mod_cast hXD
    linarith
  rw [div_lt_iff₀ (by rw [constant_size_cast_real]; positivity)]
  calc degree_weight_3 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := degree_weight_le_two_pow k s hk hs
    _ < ((1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1)) ^ ((4 * k ^ 2 + 2 * k + 1) * k) *
          (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity),
          ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) E2
    _ ≤ (period_point_functional k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (constantSizeC_1 k : ℝ) := by
        rw [constant_size_cast_real]; gcongr

theorem two_le_transform_mul_size (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : 2 ≤ period_point_functional k s * constantSizeC_1 k := by
  have hXD := polynomial_power_le_exponential k s hs
  have hX2 := two_le_growth_factor k s hk
  have decode_assignment := quadratic_lt_double_exponential k hk
  have h_lt_565 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [complexity_factor_eq_reciprocal k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_lt_565]
  have hN : 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC_1 k := by
    calc 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
        ≤ 2 * 2 ^ (4 * k ^ 2 + 10 * k + 11) := Nat.mul_le_mul le_rfl hXD
      _ = 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) decode_assignment.le
  exact_mod_cast hN

theorem auxiliary_polynomial_inequalities (k : ℕ) (hk : 1 ≤ k) :
    3 * k + 4 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (k + 1) * (2 * k + 2) ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    k + 1 ≤ 12 * k ^ 3 ∧ 3 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (4 * k ^ 2 + 2 * k + 1) * k ≤ 12 * k ^ 3 := by
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega, by nlinarith⟩

theorem cubic_le_exponential (k : ℕ) : 12 * k ^ 3 ≤ 2 ^ (3 * k + 4) := by
  have a : k ^ 3 ≤ 2 ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (lift_factorial_bounds k).le 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  calc 12 * k ^ 3 ≤ 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ (3 * k + 4) := by rw [pow_add]; ring

theorem genus_and_dimension_bounds (k g e : ℕ) (hk : 1 ≤ k) (hg : g ≤ 2 ^ e) (h_loc_4200 : 3 * k + 4 ≤ e)
    (intertwine_transformed_operator : (k + 1) * (2 * k + 2) ≤ e) (he : e * (2 * k + 5) < 2 ^ 2 ^ (k + 4)) :
    g < constantSizeC_1 k ∧ ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ constantSizeC_1 k ∧
    (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ constantSizeC_1 k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ e := ⟨_, rfl⟩
  rw [← hH] at hg
  have hHL : H ^ (2 * k + 5) ≤ constantSizeC_1 k := by
    rw [hH, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) he.le
  have hme_113 : e < 2 ^ 2 ^ (k + 4) := by
    have : e ≤ e * (2 * k + 5) := Nat.le_mul_of_pos_right e (by omega)
    omega
  have h_le_2766 : 8 ≤ H := by
    rw [hH]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 12 * k ^ 3 ≤ H := by
    rw [hH]; exact (cubic_le_exponential k).trans (Nat.pow_le_pow_right (by norm_num) h_loc_4200)
  have val_151 : k + 1 ≤ H := by
    have : k + 1 ≤ 12 * k ^ 3 := (auxiliary_polynomial_inequalities k hk).2.2.1
    omega
  have valuation_condition_of_analytic_hypotheses : (k + 2) ^ (2 * k + 2) ≤ H := by
    have a : k + 2 ≤ 2 ^ (k + 1) := lift_factorial_bounds (k + 1)
    rw [hH]
    calc (k + 2) ^ (2 * k + 2) ≤ (2 ^ (k + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left a _
      _ = 2 ^ ((k + 1) * (2 * k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) intertwine_transformed_operator
  have h_loc_6497 : H ^ 5 ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ H := hg
      _ = 2 ^ e := hH
      _ < 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_lt_pow_right (by norm_num) hme_113
  · have a : (k + 1) * ((g + 2) * (k + 1)) + 2 ≤ H * ((H + H) * H) + H :=
      Nat.add_le_add (Nat.mul_le_mul val_151 (Nat.mul_le_mul (Nat.add_le_add hg (by omega)) val_151)) (by omega)
    have evr_100 : 8 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ h_le_2766
    have blm_100 : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    have b : H * ((H + H) * H) + H ≤ H ^ 4 := by
      have e1 : H ^ 4 = H * H ^ 3 := by ring
      have e2 : H * ((H + H) * H) = 2 * H ^ 3 := by ring
      omega
    calc ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ H ^ 4 * H :=
          Nat.mul_le_mul (a.trans b) h12
      _ = H ^ 5 := by ring
      _ ≤ H ^ (2 * k + 5) := h_loc_6497
      _ ≤ constantSizeC_1 k := hHL
  · have exi_122 : g + 2 ≤ H * H := by
      have : 2 * H ≤ H * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have evr_100 : (g + 2) ^ k ≤ H ^ (2 * k) := by
      calc (g + 2) ^ k ≤ (H * H) ^ k := Nat.pow_le_pow_left exi_122 k
        _ = H ^ (2 * k) := by ring
    have blm_100 : H ≤ H ^ (2 * k) := Nat.le_self_pow (by omega) H
    have def_100 : (g + 2) ^ k + 8 ≤ H ^ (2 * k + 1) := by
      have e1 : H ^ (2 * k + 1) = H ^ (2 * k) * H := pow_succ _ _
      have e2 : H ^ (2 * k) * 2 ≤ H ^ (2 * k) * H := Nat.mul_le_mul le_rfl (by omega)
      omega
    calc (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ H * H ^ (2 * k + 1) := Nat.mul_le_mul valuation_condition_of_analytic_hypotheses def_100
      _ = H ^ (2 * k + 2) := by ring
      _ ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ constantSizeC_1 k := hHL

theorem modular_level_and_chart_bounds (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : ∀ d n : ℕ, d ≤ k → n ≤ k →
    chart_repr_eventually_eq_comp d n k s < constantSizeC_1 k ∧
    (k + 1 : ℝ) * Real.log ((chart_repr_eventually_eq_comp d n k s + 2) * (k + 1)) + 2 ≤ assemble_modular_levels k / k * constantSizeC_1 k ∧
    (k + 2) ^ (2 * k + 2) * ((chart_repr_eventually_eq_comp d n k s + 2) ^ k + 8) ≤ constantSizeC_1 k := by
  intro d n hd hn
  have hP1 : 1 ≤ 3 ^ (k * k) := Nat.one_le_pow _ _ (by norm_num)
  have hp := auxiliary_polynomial_inequalities k hk
  have h_loc_21733 : k + (4 * k ^ 2 + 10 * k + 11) + 4 ≤ (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) :=
    Nat.le_mul_of_pos_right _ hP1
  have hE : (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) * (2 * k + 5) < 2 ^ 2 ^ (k + 4) := by
    have := chart_exponent_lt_double_exponential k hk
    rw [mul_right_comm]; exact this
  obtain ⟨h1, h2, h3⟩ := genus_and_dimension_bounds k (chart_repr_eventually_eq_comp d n k s) _ hk (chart_bound_le_two_pow d n k s hk hs hd hn)
    (hp.1.trans h_loc_21733) (hp.2.1.trans h_loc_21733) hE
  refine ⟨h1, ?_, h3⟩
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0 : ℝ) < ((chart_repr_eventually_eq_comp d n k s : ℝ) + 2) * (k + 1) := by positivity
  have exh_100 := Real.log_le_sub_one_of_pos hx
  have heq : assemble_modular_levels k / k * (constantSizeC_1 k : ℝ) = (constantSizeC_1 k : ℝ) / (12 * (k : ℝ) ^ 3) := by
    unfold assemble_modular_levels; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  have hN' : (((k : ℝ) + 1) * (((chart_repr_eventually_eq_comp d n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC_1 k := by
    exact_mod_cast h2
  refine le_trans ?_ hN'
  gcongr
  linarith

theorem degree_factor_le_size_constant (k : ℕ) (hk : 1 ≤ k) : (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC_1 k := by
  have decode_assignment := quadratic_lt_double_exponential k hk
  have hp := (auxiliary_polynomial_inequalities k hk).2.2.2.2
  have h3 := cubic_le_exponential k
  have ten_101 : 2 ^ (3 * k + 4) ≤ 2 ^ 2 ^ 2 ^ (k + 4) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : 3 * k + 4 ≤ 4 * k ^ 2 + 10 * k + 11 + 1 := by omega
    omega
  unfold constantSizeC_1
  omega

theorem log_size_le_scaled_size (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (constantSizeC_1 k) + k * Real.log (k + 1) + 2 ≤ constantSizeC_1 k / (12 * (k : ℝ) ^ 3) := by
  have hw := lift_factorial_bounds k
  have finitary_prime_condition := linear_add_pow_lt_double_exponential k hk
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_5194 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h_lt_325 : (0 : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by positivity
  have h_loc_16368 : Real.log (constantSizeC_1 k : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by
    rw [constant_size_cast_real, Real.log_pow]
    exact mul_le_of_le_one_right h_lt_325 h_loc_5194.le
  have hlk : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  rw [le_div_iff₀ (by positivity)]
  have hN : (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3) ≤ constantSizeC_1 k := by
    have h_le_229 := cubic_le_exponential k
    have hL2 : 2 ≤ 2 ^ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have a1 : k * 2 ^ 2 ^ (k + 4) + k * k + 2 ≤ (k + 1) ^ 2 * 2 ^ 2 ^ (k + 4) := by nlinarith
    have a2 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
      calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3)
        ≤ (2 ^ (2 * k) * 2 ^ 2 ^ (k + 4)) * 2 ^ (3 * k + 4) :=
          Nat.mul_le_mul (a1.trans (Nat.mul_le_mul a2 le_rfl)) h_le_229
      _ = 2 ^ (5 * k + 4 + 2 ^ (k + 4)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ constantSizeC_1 k := Nat.pow_le_pow_right (by norm_num) finitary_prime_condition.le
  have hN' : ((k : ℝ) * ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) + k * k + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC_1 k := by
    exact_mod_cast hN
  refine le_trans ?_ hN'
  gcongr

theorem transform_pos (k s : ℕ) (hk : 1 ≤ k) : 0 < period_point_functional k s := by
  have hX2 := two_le_growth_factor k s hk
  have h_lt_565 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [complexity_factor_eq_reciprocal k s hk]
  exact one_div_pos.mpr h_lt_565

theorem polynomial_degree_hypothesis_holds : encoding_polynomial_degree_hypothesis := by
  intro k s hk hs
  exact ⟨weight_ratio_lt_half_transform_pow k s hk hs, transform_pos k s hk, two_le_transform_mul_size k s hk hs, polynomial_weight_zero_lt_one k s hk hs, modular_level_and_chart_bounds k s hk hs, degree_factor_le_size_constant k hk, log_size_le_scaled_size k hk⟩

end w_arith.ConstantTuple_1
