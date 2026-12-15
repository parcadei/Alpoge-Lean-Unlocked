import P.IntegerLogSizeInfinitePlaceLaws_M20832

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable packing_parameter_bound_1 inv_forty_mul_sixth_power exists_integral_lift_of_integer diagonal_homeomorph level_operator_weight augmented_variable_weight weighted_degree)

namespace IntegralPolynomials_3

theorem packing_parameter_cast (n k : ℕ) : (packing_parameter_bound_1 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [packing_parameter_bound_1]

theorem lift_le_mul_sq {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    exists_integral_lift_of_integer n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold exists_integral_lift_of_integer
  rw [Nat.ceil_le, packing_parameter_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem polynomial_weight_bounds (k : ℕ) (hk : 1 ≤ k) : 0 < inv_forty_mul_sixth_power k ∧ inv_forty_mul_sixth_power k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have abv_100 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold inv_forty_mul_sixth_power
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem packing_reciprocal_bounds (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (packing_parameter_bound_1 n k : ℝ) ∧ 1 / (packing_parameter_bound_1 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_loc_9582 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [packing_parameter_cast]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h_loc_9582⟩

theorem four_le_diagonal_scale (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ diagonal_homeomorph k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [diagonal_homeomorph, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem scaled_ratio_mem_quarter_interval (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / diagonal_homeomorph k ∧ a / diagonal_homeomorph k ≤ 1 / 4 := by
  have h4 := four_le_diagonal_scale k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem level_weight_bounds (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ level_operator_weight n k ∧ level_operator_weight n k ≤ 1 / 4 := by
  have := polynomial_weight_bounds k hk
  have := packing_reciprocal_bounds n k hk
  exact scaled_ratio_mem_quarter_interval k hk (by linarith) (by linarith)

theorem level_operator_weight_bound_1 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have polynomial_extension : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold level_operator_weight inv_forty_mul_sixth_power diagonal_homeomorph
    rw [packing_parameter_cast]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := scaled_ratio_mem_quarter_interval k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity) (by linarith)
  simpa [diagonal_homeomorph] using this.2

theorem lift_mul_weight_bounds {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (exists_integral_lift_of_integer n k τ l : ℝ) * level_operator_weight n k ∧ (exists_integral_lift_of_integer n k τ l : ℝ) * level_operator_weight n k ≤ 1 / 4 := by
  have ht := level_weight_bounds n k hk
  have hκ : (exists_integral_lift_of_integer n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast lift_le_mul_sq n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (exists_integral_lift_of_integer n k τ l : ℝ) * level_operator_weight n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * level_operator_weight n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := level_operator_weight_bound_1 n k hk hnk

theorem weighted_degree_variable {ι : Type} (w : ι → ℕ) (i : ι) : weighted_degree w (X i : MvPolynomial ι ℤ) = w i := by
  simp [weighted_degree, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end IntegralPolynomials_3

open IntegralPolynomials_3 in
theorem lift_and_augmented_weight_bounds : number_field_polynomial_hypothesis_1 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := level_weight_bounds n k hk
  have he := polynomial_weight_bounds k hk
  have hr := packing_reciprocal_bounds n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, lift_le_mul_sq n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact lift_mul_weight_bounds n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [augmented_variable_weight_1, augmented_variable_weight, indexed_variable_family, weighted_degree_variable] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [four_le_diagonal_scale k hk])
      · simpa [one_div] using lift_mul_weight_bounds n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using scaled_ratio_mem_quarter_interval k hk (a := 1 / 4 + inv_forty_mul_sixth_power k) (by linarith) (by linarith)
      · simpa [one_div] using scaled_ratio_mem_quarter_interval k hk (a := 1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) (by linarith) (by linarith)
  · simp [augmented_variable_weight_1, augmented_variable_weight, augmented_variable, indexed_variable_family, weighted_degree_variable]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
