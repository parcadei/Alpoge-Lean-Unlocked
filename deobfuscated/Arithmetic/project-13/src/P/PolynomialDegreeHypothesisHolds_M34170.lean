import P.EncodingSizeBounds_M89925
import P.DifferentialExtensionConditionHolds_M02278

open scoped BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1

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

theorem two_le_growth_factor (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem polynomial_size_bound_eq (k s : ℕ) (hk : 1 ≤ k) :
    polynomial_size_bound_5 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold polynomial_size_bound_5
  rw [complexity_factor_eq_reciprocal k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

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
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
        Finset.sum_ite_eq']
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

theorem transform_pos (k s : ℕ) (hk : 1 ≤ k) : 0 < period_point_functional k s := by
  have hX2 := two_le_growth_factor k s hk
  have h_lt_565 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [complexity_factor_eq_reciprocal k s hk]
  exact one_div_pos.mpr h_lt_565

end w_arith.ConstantTuple_1
