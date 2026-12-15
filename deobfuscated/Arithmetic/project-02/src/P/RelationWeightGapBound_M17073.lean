import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open w_arith.V.number_field_polynomial_2

private lemma quadratic_growth_lower_bounds (h : matrix_independence_hypothesis) (a β : ℕ) :
    a ≤ quadratic_growth_sequence a β ∧ 2 ^ (β + 1) ≤ quadratic_growth_sequence a β ∧ 1 ≤ quadratic_growth_sequence a β := by
  have hR : polynomial_size_bound_4 a β ≤ quadratic_growth_sequence a β := by
    have h1 : polynomial_size_bound_4 a β ≤ valuation_exponent_bound 0 (polynomial_size_bound_4 a β) :=
      (h.1 0 0 (polynomial_size_bound_4 a β) (polynomial_size_bound_4 a β) le_rfl le_rfl).2.2.1
    exact h1.trans (Nat.le_self_pow (by norm_num) _)
  have hk : ∀ k, k ≤ (a + 11) ^ 163 * (β + 1) → 2 ^ k ≤ quadratic_growth_sequence a β := by
    intro k hk
    refine le_trans (b := polynomial_size_bound_4 a β) ?_ hR
    rw [polynomial_size_bound_4]
    exact Nat.pow_le_pow_right (by norm_num) hk
  have hpos : 0 < (a + 11) ^ 163 := pow_pos (by omega) 163
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.lt_two_pow_self).le.trans (hk a ?_)
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  · exact hk _ (Nat.le_mul_of_pos_left _ hpos)
  · exact (Nat.one_le_two_pow).trans (hk 0 (Nat.zero_le _))

private lemma quadratic_sequence_genus_bound (h : matrix_independence_hypothesis) (a β L d : ℕ) (hd : d ≤ a) :
    4 * quadratic_growth_sequence a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤
      size (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 6) := by
  obtain ⟨ha, hb, h1⟩ := quadratic_growth_lower_bounds h a β
  set A := quadratic_growth_sequence a β
  set L' := L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 6
  have hb' : 2 ^ (β + 3) ≤ 4 * A := by
    rw [show β + 3 = β + 1 + 2 by omega, pow_add]; omega
  calc 4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤ 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 := by
        gcongr; omega
    _ ≤ (1000 * (A + 1)) ^ 6 := by
        have : A ≤ 1000 * (A + 1) := by omega
        calc 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 = 48 * A ^ 6 := by ring
          _ ≤ 1000 * (A + 1) ^ 6 := by gcongr <;> omega
          _ ≤ (1000 * (A + 1)) ^ 6 := by rw [mul_pow]; gcongr; norm_num
    _ ≤ L' := by simp only [L', submodule_dimension_bound_of_span]; omega
    _ ≤ 2 ^ L' := (Nat.lt_two_pow_self).le
    _ ≤ size L' := Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le

private lemma genus_add_one_le_depth_mul (h : matrix_independence_hypothesis) (a β L : ℕ) (hL : quadratic_growth_sequence a β ≤ L) :
    L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 6 + 1 ≤ depth a β * L := by
  obtain ⟨-, -, h1⟩ := quadratic_growth_lower_bounds h a β
  set A := quadratic_growth_sequence a β
  have hm : 1 ≤ encard_ge_of_short_vector (a ^ 2 + 1) A := (h.1 (a ^ 2 + 1) (a ^ 2 + 1) A A le_rfl le_rfl).2.2.2.2.1
  have hc : 2 ≤ 1000 * (A + 1) := by omega
  have coefficient_norm_4 : 1 ≤ L := h1.trans hL
  set c := 1000 * (A + 1)
  have h_linIndep_45 : c ^ 9 ≤ depth a β := by
    simp only [depth, submodule_dimension_bound_of_span]; exact Nat.le_mul_of_pos_right _ hm
  have abv_100 : c + c ^ 6 + 1 ≤ c ^ 9 - 1 := by
    have e1 : c ≤ c ^ 6 := Nat.le_self_pow (by norm_num) c
    have e2 : 4 * c ^ 6 ≤ c ^ 9 := by
      calc 4 * c ^ 6 ≤ c ^ 3 * c ^ 6 := by
            gcongr; calc 4 ≤ 2 ^ 3 := by norm_num
              _ ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
        _ = c ^ 9 := by ring
    have spe_100 : 1 ≤ c ^ 6 := Nat.one_le_pow _ _ (by omega)
    omega
  calc L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 6 + 1 = L + (c + c ^ 6 + 1) := by simp only [submodule_dimension_bound_of_span, c, pow_one]; ring
    _ ≤ L + (c ^ 9 - 1) * L := by
        have := Nat.le_mul_of_pos_right (c ^ 9 - 1) coefficient_norm_4; omega
    _ = c ^ 9 * L := by
        have : 1 ≤ c ^ 9 := Nat.one_le_pow _ _ (by omega)
        zify [this]; ring
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ h_linIndep_45

private lemma relation_weight_gap_bound (h : matrix_independence_hypothesis) (a β L m d : ℕ) (hd : d ≤ a) (hL : quadratic_growth_sequence a β ≤ L) :
    4 * quadratic_growth_sequence a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 *
        size (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 6) ≤
      (m + 2) ^ size (depth a β * L) := by
  set L' := L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1 + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 6
  set D := depth a β * L
  have hD : L' + 1 ≤ D := genus_add_one_le_depth_mul h a β L hL
  calc _ ≤ size L' * size L' := Nat.mul_le_mul_right _ (quadratic_sequence_genus_bound h a β L d hd)
    _ = size (L' + 1) := by simp only [size, pow_succ, pow_mul]; ring
    _ ≤ size D := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hD)
    _ ≤ 2 ^ size D := (Nat.lt_two_pow_self).le
    _ ≤ (m + 2) ^ size D := Nat.pow_le_pow_left (by omega) _

theorem real_log_estimate_5 : quadratic_growth_log_budget := by
  intro h a β X L m d J ha hd hX hL blo_104
  dsimp only
  have log_height_nat_cast_le_finrank_mul := relation_weight_gap_bound h a β L m d hd hL
  obtain ⟨-, -, hA⟩ := quadratic_growth_lower_bounds h a β
  generalize depth a β * L = D at blo_104 log_height_nat_cast_le_finrank_mul
  generalize quadratic_growth_sequence a β = A at hA log_height_nat_cast_le_finrank_mul ⊢
  generalize L + submodule_dimension_bound_of_span A 1 + submodule_dimension_bound_of_span A 6 = K at log_height_nat_cast_le_finrank_mul ⊢
  have h_le_2154 : 0.6931471803 < Real.log X :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hM : Real.log ((X ^ size K : ℕ) : ℝ) = (size K : ℝ) * Real.log X := by
    push_cast; exact Real.log_pow _ _
  generalize Real.log ((X ^ size K : ℕ) : ℝ) = exists_uniform_length_of_degree_growth at hM ⊢
  have hsize : (2 : ℝ) ≤ size K := by
    have : 2 ≤ size K := by
      simp only [size]; exact Nat.le_self_pow (by positivity) 2
    exact_mod_cast this
  have h_le_2254 : 1 ≤ exists_uniform_length_of_degree_growth := by rw [hM]; nlinarith
  have h_loc_3471 : ((4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 * size K : ℕ) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast log_height_nat_cast_le_finrank_mul) (by linarith)).trans blo_104
  push_cast at h_loc_3471
  clear log_height_nat_cast_le_finrank_mul
  have hc : (0 : ℝ) < 2 ^ (β + 3) * a ^ 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  have h2 : 4 * (A : ℝ) ^ 2 * (d + 2) * exists_uniform_length_of_degree_growth ≤ J / (2 ^ (β + 3) * a ^ 2) := by
    rw [le_div_iff₀ hc, hM]; linarith
  refine ⟨?_, h2, ?_⟩
  · have ten_101 : (2 : ℕ) ≤ (m + 2) ^ size D :=
      (show 2 ≤ m + 2 by omega).trans (Nat.le_self_pow (by simp [size]) _)
    have : (2 : ℝ) ≤ ((m + 2) ^ size D : ℕ) := by exact_mod_cast ten_101
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log X by linarith)
    linarith
  · have e2 : J / (2 ^ (β + 2) * a ^ 2) = 2 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 2 + 1 by omega, pow_succ]; field_simp; ring
    have e1 : J / (2 ^ (β + 1) * a ^ 2) = 4 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 1 + 2 by omega, pow_add]; field_simp; ring
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have h_loc_15676 : 8 * exists_uniform_length_of_degree_growth ≤ 4 * (A : ℝ) ^ 2 * (d + 2) * exists_uniform_length_of_degree_growth := by
      have h_loc_9582 : (8 : ℝ) ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by
        have h1 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hA1
        have h0 : (0 : ℝ) ≤ d := by positivity
        calc (8 : ℝ) = 4 * 1 * (0 + 2) := by norm_num
          _ ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by gcongr
      exact mul_le_mul_of_nonneg_right h_loc_9582 (by linarith)
    rw [e1, e2]; linarith

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
