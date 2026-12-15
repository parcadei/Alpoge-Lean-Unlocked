module
public import P.RationalFiberCardBound_M40494

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

private theorem fifth_le_rpow_neg_sixth {Z : ℝ} (int_109 : 0 < Z) (hZ' : Z ≤ 6912) :
    1 / 5 ≤ Z ^ (-(1 : ℝ) / 6) := by
  have h : Z ^ ((1 : ℝ) / 6) ≤ 5 :=
    calc Z ^ ((1 : ℝ) / 6) ≤ ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow int_109.le (by norm_num; linarith) (by norm_num)
      _ = 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [neg_div, Real.rpow_neg int_109.le, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos int_109 _) h

private theorem pair_factor_zero_left (B : ℤ) : model_arithmetic_size 0 B = 1 := by
  simp [model_arithmetic_size, local_rational_factor]

private theorem pair_factor_zero_right {A : ℤ} (hA : A ≠ 0) : model_arithmetic_size A 0 = 1728 := by
  have h : local_rational_factor A 0 = 1728 := by
    rw [local_rational_factor, weierstrass_invariant]
    push_cast
    field_simp
    ring
  rw [model_arithmetic_size, h]
  rfl

theorem pair_factor_computability : finite_search_condition := by
  intro C₁ C₂ h_loc_18029 h_arg_14038 blo_104 n X Z hX int_109 S hS
  have h_lt_305 : 0 < Z := by linarith
  have hXZ : 0 ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by positivity
  simp only [combined_measure_bound_1]
  push_cast
  rcases le_or_gt Z 6912 with h_le_7113 | h_loc_18142
  · have hcard := h_arg_14038 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    have ten_101 : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have h_loc_16261 := fifth_le_rpow_neg_sixth h_lt_305 h_le_7113
    have bounded_field_representation_one : 1 ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by linarith
    calc (S.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := hcard
      _ ≤ C₂ n * (X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6))) := by
          gcongr
          exact ten_101.trans (le_mul_of_one_le_right (by positivity) bounded_field_representation_one)
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₁ n)) hXZ]
  · have h_loc_7251 : ∀ q ∈ S, model_range_condition X (Z / 6912) q.1 q.2 := by
      intro q hq
      obtain ⟨h_loc_10644, hD, hN, hj⟩ := hS q hq
      have hA : q.1 ≠ 0 := by
        intro h
        rw [h, pair_factor_zero_left] at hj
        push_cast at hj
        linarith
      have hB : q.2 ≠ 0 := by
        intro h
        rw [h, pair_factor_zero_right hA] at hj
        push_cast at hj
        linarith
      refine ⟨h_loc_10644, hA, hB, hD, hN, ?_⟩
      rw [div_le_iff₀ (by norm_num)]
      calc Z ≤ model_arithmetic_size q.1 q.2 := hj
        _ ≤ ((6912 * integer_pair_scale q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast blo_104 q.1 q.2 hD
        _ = integer_pair_scale q.1 q.2 * 6912 := by push_cast; ring
    have hcard :=
      h_loc_18029 n X (Z / 6912) hX (by rw [le_div_iff₀ (by norm_num)]; linarith) S h_loc_7251
    have h_loc_16261 := fifth_le_rpow_neg_sixth (Z := 6912) (by norm_num) le_rfl
    have h_loc_12931 : 0 ≤ Z ^ (-(1 : ℝ) / 6) := by positivity
    have hc : (Z / 6912) ^ (-(1 : ℝ) / 6) ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by
      rw [Real.div_rpow h_lt_305.le (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h_loc_16261 h_loc_12931]
    calc (S.card : ℝ)
        ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (Z / 6912) ^ (-(1 : ℝ) / 6) := hcard
      _ ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6)) := by gcongr
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₂ n)) hXZ]

end Corollaries_1.PrimeWeights_3
