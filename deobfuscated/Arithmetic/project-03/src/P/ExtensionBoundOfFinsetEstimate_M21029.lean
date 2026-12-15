module
public import P.AugmentedCoordinateVector_M43861
public import P.Kappa40_M96122

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem extension_bound_of_finset_estimate_1 {A : ℕ → ℕ → ℕ → ℕ} (hN : uniform_independence_bound A) (hU : finite_set_height_condition)
    (h1 : finite_set_log_condition) (hB : form_and_integer_vector_height_bounds) (h_loc_9366 : list_height_and_log_norm_bounds) : abc_inequality_bound (finite_family_degree_bound A) := by
  intro n d K _ _ hd T a x hx hsum h_loc_21909
  obtain ⟨h_ne_zero_861, hAD⟩ := hB.1 K n a
  obtain ⟨_, _, lie_103, _⟩ := h_loc_9366 K n 0 (fun _ => 0) T
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [field_tuple_height] at hAD; linarith
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcast : (finite_family_degree_bound A n d : ℝ) =
      (A n d 0 : ℝ) + ((n.choose 2 : ℝ) + 1) * (2 * n + 1) + n + 1 := by
    simp only [finite_family_degree_bound]; push_cast; ring
  rw [hcast]
  have h_loc_17774 : (0 : ℝ) ≤ A n d 0 := Nat.cast_nonneg _
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  match n, a, x, hx, hsum, h_loc_21909, h_ne_zero_861, hAD, hcast, h_loc_17774, analytic_polynomial_condition_of_special_linear, form_nonneg_of_mem with
  | 0, a, x, _, hsum, _, _, _, _, _, _, _ => simp at hsum
  | 1, a, x, _, hsum, _, h_ne_zero_861, _, _, h_loc_17774, analytic_polynomial_condition_of_special_linear, form_nonneg_of_mem =>
    have bounded_field_representation_one := h1 K a x (by simpa using hsum)
    have hpos : 0 ≤ formHeight_1 a + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T) := by positivity
    have h_loc_16179 : (1 : ℝ) ≤ (A 1 d 0 : ℝ) + ((Nat.choose 1 2 : ℕ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 1 := by
      push_cast; nlinarith
    have := mul_le_mul_of_nonneg_right h_loc_16179 (by positivity : (0 : ℝ) ≤ 1 + formHeight_1 a + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T))
    nlinarith
  | m + 2, a, x, hx, hsum, h_loc_21909, h_ne_zero_861, _, _, h_loc_17774, analytic_polynomial_condition_of_special_linear, form_nonneg_of_mem =>
    obtain ⟨h_arg_4568, hN1, h_le_8727⟩ := hU K (m + 2) T a x hx hsum h_loc_21909
    have hs : ∑ i, augmented_coordinate_vector a x i = 0 := by
      rw [Fin.sum_univ_succ]; simp only [augmented_coordinate_vector, Fin.cons_zero, Fin.cons_succ]; rw [hsum]; ring
    have key := hN (m + 2) d 0 (by omega) K hd (augmented_coordinate_vector a x) hs h_arg_4568
    simp only [Nat.cast_zero, zero_add, div_one] at key
    have h_loc_1546 : Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ) ≤ Real.log (finite_place_finset_weight T) := div_le_self lie_103 exists_normalized_moment_derivative
    have hc0 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by positivity
    have first_period_eq : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : coordinate_height_2 (augmented_coordinate_vector a x) ≤ Real.log (finite_place_finset_weight T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight_1 a := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have h_loc_15685 : Real.log (finite_place_finset_weight T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight_1 a ≤ (2 * ((m + 2 : ℕ) : ℝ) + 1) *
        (1 + formHeight_1 a + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T)) := by
      nlinarith [mul_nonneg first_period_eq hD0, mul_nonneg first_period_eq lie_103]
    have ist_101 := mul_le_mul_of_nonneg_left h_loc_15685 hc0
    have ite_101 : (A (m + 2) d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (A (m + 2) d 0 : ℝ) * (1 + formHeight_1 a + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T)) :=
      mul_le_mul_of_nonneg_left (by linarith) h_loc_17774
    have ite_102 : ((m + 2 : ℕ) : ℝ) * formHeight_1 a ≤
        ((m + 2 : ℕ) : ℝ) * (1 + formHeight_1 a + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T)) :=
      mul_le_mul_of_nonneg_left (by linarith) first_period_eq
    have hS0 : 0 ≤ 1 + formHeight_1 a + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T) := by linarith
    linarith

theorem extension_bound_of_log_estimates {A : ℕ → ℕ → ℕ → ℕ} (hN : uniform_independence_bound A) (int_109 : finite_field_family_hypothesis)
    (h2 : finite_field_family_conclusion) : abc_length_bound_spec (augmented_coordinate_pair_bound A) := by
  intro n a hsum hgcd h_loc_21909 i
  have h_le_8055 : ∀ m : ℕ, (1 : ℝ) ≤ 2 * (abc_exponent_bound m : ℝ) → (1 : ℝ) ≤ (2 * (abc_exponent_bound m : ℝ)) ^ augmented_coordinate_pair_bound A n :=
    fun m h => one_le_pow₀ h
  match n, a, hsum, hgcd, h_loc_21909, i with
  | 0, a, hsum, hgcd, _, _ =>
    exfalso
    have h0 : a 0 = 0 := by simpa using hsum
    have : Finset.univ.gcd a = 0 := Finset.gcd_eq_zero_iff.mpr (by intro j _; fin_cases j; exact h0)
    rw [this] at hgcd; exact zero_ne_one hgcd
  | 1, a, hsum, hgcd, h_loc_21909, i =>
    have eva_108 : ∀ j, a j ≠ 0 := by
      intro j hj
      have := h_loc_21909 {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨_, hR, _⟩ := int_109 1 a hgcd eva_108
    have hei_103 : a 0 + a 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hi := h2.1 a hei_103 hgcd i
    have : |(a i : ℝ)| = 1 := by exact_mod_cast hi
    rw [this]
    exact h_le_8055 _ (by linarith)
  | m + 2, a, hsum, hgcd, h_loc_21909, i =>
    have eva_108 : ∀ j, a j ≠ 0 := by
      intro j hj
      have := h_loc_21909 {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨hH, hU, hR, hle⟩ := int_109 (m + 2) a hgcd eva_108
    have h_loc_17890 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
    have h_loc_22454 : integer_exponent_condition (fun j => (a j : ℚ)) := by
      intro I hI h_loc_15040 h
      apply h_loc_21909 I hI h_loc_15040
      simp only at h
      exact_mod_cast h
    have key := hN (m + 2) 1 0 (by omega) ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) h_loc_17890 h_loc_22454
    rw [hH, h2.2] at key
    push_cast at key
    have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (eva_108 i)
    have h_loc_5194 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h_loc_5599 : (0 : ℝ) < abc_exponent_bound (∏ j, (a j).natAbs) := by linarith
    have h_le_6019 : 0 ≤ Real.log (abc_exponent_bound (∏ j, (a j).natAbs) : ℝ) := Real.log_nonneg hR
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    have h_loc_3811 : Real.log |(a i : ℝ)| ≤ Real.log (integer_vector_height a) := Real.log_le_log (by linarith) (hle i)
    have h_ne_zero_861 : (0 : ℝ) ≤ A (m + 2) 1 0 := Nat.cast_nonneg _
    have hcast : ((augmented_coordinate_pair_bound A (m + 2) : ℕ) : ℝ) =
        2 * (A (m + 2) 1 0 : ℝ) + (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by
      simp only [augmented_coordinate_pair_bound]; push_cast; ring
    rw [hcast]
    have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at analytic_polynomial_condition_of_special_linear ⊢
    have hU' := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ).choose 2 : ℝ) + 1)
    push_cast at hU'
    nlinarith [mul_nonneg h_ne_zero_861 h_le_6019, mul_nonneg analytic_polynomial_condition_of_special_linear h_le_6019, mul_le_mul_of_nonneg_left h_loc_5194 h_ne_zero_861]

end w_arith.Roth_1.Subspace_1
