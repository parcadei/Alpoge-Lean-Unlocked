module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.BlockLogBounds

theorem inverse_power_error_bound_1 {o T G σ' k arithmetic_compatibility_of_three_comparisons NF S K Λ h_le_7400 exists_pow_bound_entries bounded_degree_functions sh : ℝ} (c₁ c : ℕ)
    (hT : 100 ≤ T) (hle_120 : T ≤ G) (hσ : 1 ≤ σ') (matrix_comparison_of_local_data : 0 ≤ k) (h_mem_1543 : k ≤ T) (ho : o = (T ^ (c₁ + 10))⁻¹)
    (h_loc_21076 : 0 ≤ arithmetic_compatibility_of_three_comparisons) (h_loc_4634 : arithmetic_compatibility_of_three_comparisons ≤ T * G ^ 7) (h_arg_11209 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * T + σ' + 4))
    (hS : S = arithmetic_compatibility_of_three_comparisons + NF + G ^ 4 + 2) (hK : K = o ^ 2 / (8 * S + 4 * arithmetic_compatibility_of_three_comparisons + 1))
    (h_le_7986 : 0 ≤ h_le_7400) (h_loc_22266 : h_le_7400 ≤ k * (σ' * G ^ 20))
    (h_le_1570 : exists_pow_bound_entries = 2 * arithmetic_compatibility_of_three_comparisons * (h_le_7400 + 2000 * arithmetic_compatibility_of_three_comparisons ^ 2 * (T ^ 2 + Real.log (2 * arithmetic_compatibility_of_three_comparisons))))
    (hfH : bounded_degree_functions = h_le_7400 + arithmetic_compatibility_of_three_comparisons ^ 2 * T ^ 2 + 2000 * arithmetic_compatibility_of_three_comparisons ^ 2 * (T ^ 2 + Real.log (2 * arithmetic_compatibility_of_three_comparisons)))
    (hc : 3 * c₁ + 100 ≤ c) (hΛ : (σ' * G * T) ^ c ≤ Λ)
    (h_loc_20222 : sh ≤ (T ^ (c₁ + 10))⁻¹ + (T + 1) ^ 2 * (1 + T) / Λ) :
    sh + exists_pow_bound_entries / (K * Λ) + (bounded_degree_functions + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) < 1 := by
  have adj_101 : 0 < T := by linarith
  have hne_106 : 0 < G := by linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have h_le_6533 : 0 < σ' := by linarith
  set P : ℝ := T ^ (c₁ + 10) with h_arg_7160
  have h_loc_6248 : T ≤ P := le_self_pow₀ (by linarith) (by omega)
  have hP0 : 0 < P := by linarith
  have hlo_167 : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ continuous_matrix_eq h
  have h_lt_1250 : ∀ a : ℕ, 0 < G ^ a := fun a => pow_pos hne_106 a
  have h_le_1516 : ∀ a : ℕ, G ^ a ≤ σ' * G ^ a := fun a => le_mul_of_one_le_left (h_lt_1250 a).le hσ
  have h_loc_213 : k ≤ G := h_mem_1543.trans hle_120
  have polynomial_matrix_identity : 1 ≤ G ^ 8 := one_le_pow₀ continuous_matrix_eq
  have h_le_922 : arithmetic_compatibility_of_three_comparisons ≤ G ^ 8 := by
    calc arithmetic_compatibility_of_three_comparisons ≤ T * G ^ 7 := h_loc_4634
      _ ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right hle_120 (h_lt_1250 7).le
      _ = G ^ 8 := by ring
  have h_le_6365 : NF ≤ 6 * σ' * G ^ 2 := by
    have a1 : σ' * T ≤ σ' * G := mul_le_mul_of_nonneg_left hle_120 h_le_6533.le
    have a2 : σ' ≤ σ' * G := le_mul_of_one_le_right h_le_6533.le continuous_matrix_eq
    have a3 : 1 ≤ σ' * G := one_le_mul_of_one_le_of_one_le hσ continuous_matrix_eq
    have combine_arithmetic_bounds : σ' * T + σ' + 4 ≤ 6 * σ' * G := by linarith
    calc NF ≤ k * (σ' * T + σ' + 4) := hNF
      _ ≤ G * (6 * σ' * G) := mul_le_mul h_loc_213 combine_arithmetic_bounds (by positivity) hne_106.le
      _ = 6 * σ' * G ^ 2 := by ring
  have valuation_extension_6 : S ≤ 10 * σ' * G ^ 8 := by
    have h1 := hlo_167 2 8 (by norm_num)
    have h2 := hlo_167 4 8 (by norm_num)
    have h4 : σ' * G ^ 2 ≤ σ' * G ^ 8 := mul_le_mul_of_nonneg_left h1 h_le_6533.le
    have h5 := h_le_1516 8
    rw [hS]
    linarith
  have hS2 : 2 ≤ S := by
    have := (h_lt_1250 4).le
    rw [hS]
    linarith
  set den : ℝ := 8 * S + 4 * arithmetic_compatibility_of_three_comparisons + 1 with h_arg_9923
  have h_loc_14399 : 0 < den := by linarith
  have hden : den ≤ 85 * σ' * G ^ 8 := by
    have h5 := h_le_1516 8
    linarith
  have h_le_5705 : h_le_7400 ≤ σ' * G ^ 21 := by
    calc h_le_7400 ≤ k * (σ' * G ^ 20) := h_loc_22266
      _ ≤ G * (σ' * G ^ 20) := mul_le_mul_of_nonneg_right h_loc_213 (by positivity)
      _ = σ' * G ^ 21 := by ring
  have exh_100 : Real.log (2 * arithmetic_compatibility_of_three_comparisons) ≤ 2 * G ^ 8 := (Real.log_le_self (by positivity)).trans (by linarith)
  have polynomial_relation_iff : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ adj_101.le hle_120 2
  have hL : T ^ 2 + Real.log (2 * arithmetic_compatibility_of_three_comparisons) ≤ 3 * G ^ 8 := by
    have := hlo_167 2 8 (by norm_num)
    linarith
  have h_loc_1009 : arithmetic_compatibility_of_three_comparisons ^ 2 ≤ G ^ 16 := by
    calc arithmetic_compatibility_of_three_comparisons ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ h_loc_21076 h_le_922 2
      _ = G ^ 16 := by ring
  have hW : 2000 * arithmetic_compatibility_of_three_comparisons ^ 2 * (T ^ 2 + Real.log (2 * arithmetic_compatibility_of_three_comparisons)) ≤ 6000 * G ^ 24 := by
    calc 2000 * arithmetic_compatibility_of_three_comparisons ^ 2 * (T ^ 2 + Real.log (2 * arithmetic_compatibility_of_three_comparisons)) ≤ 2000 * arithmetic_compatibility_of_three_comparisons ^ 2 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ 2000 * G ^ 16 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_1009 (by norm_num)) (by positivity)
      _ = 6000 * G ^ 24 := by ring
  have h_le_8603 : σ' * G ^ 21 ≤ σ' * G ^ 24 := mul_le_mul_of_nonneg_left (hlo_167 21 24 (by norm_num)) h_le_6533.le
  have h_loc_19667 := h_le_1516 24
  have h_le_6742 : exists_pow_bound_entries ≤ 12002 * σ' * G ^ 32 := by
    rw [h_le_1570]
    have hY : h_le_7400 + 2000 * arithmetic_compatibility_of_three_comparisons ^ 2 * (T ^ 2 + Real.log (2 * arithmetic_compatibility_of_three_comparisons)) ≤ 6001 * σ' * G ^ 24 := by linarith
    calc 2 * arithmetic_compatibility_of_three_comparisons * (h_le_7400 + 2000 * arithmetic_compatibility_of_three_comparisons ^ 2 * (T ^ 2 + Real.log (2 * arithmetic_compatibility_of_three_comparisons))) ≤ 2 * arithmetic_compatibility_of_three_comparisons * (6001 * σ' * G ^ 24) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ 2 * G ^ 8 * (6001 * σ' * G ^ 24) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 12002 * σ' * G ^ 32 := by ring
  have h_le_3468 : bounded_degree_functions ≤ 6002 * σ' * G ^ 24 := by
    rw [hfH]
    have h1 : arithmetic_compatibility_of_three_comparisons ^ 2 * T ^ 2 ≤ G ^ 16 * G ^ 2 := mul_le_mul h_loc_1009 polynomial_relation_iff (by positivity) (by positivity)
    have h2 : G ^ 16 * G ^ 2 ≤ σ' * G ^ 24 := by
      calc G ^ 16 * G ^ 2 = G ^ 18 := by ring
        _ ≤ G ^ 24 := hlo_167 18 24 (by norm_num)
        _ ≤ σ' * G ^ 24 := h_loc_19667
    linarith
  have h_le_8379 : 2000 * S * (2 * S / o) = 4000 * S ^ 2 * P := by
    rw [ho, div_inv_eq_mul]; ring
  have h_le_256 : S ^ 2 ≤ 100 * σ' ^ 2 * G ^ 16 := by
    calc S ^ 2 ≤ (10 * σ' * G ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith) valuation_extension_6 2
      _ = 100 * σ' ^ 2 * G ^ 16 := by ring
  have h_loc_1596 : 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16 * P) := by
    have : 4000 * S ^ 2 ≤ 400000 * (σ' ^ 2 * G ^ 16) := by linarith
    calc 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16) * P := mul_le_mul_of_nonneg_right this hP0.le
      _ = 400000 * (σ' ^ 2 * G ^ 16 * P) := by ring
  set Z : ℝ := σ' ^ 2 * G ^ 32 * P with h_arg_9428
  have h_diff : 0 ≤ Z := by positivity
  have h_loc_11807 : σ' ≤ σ' ^ 2 := by nlinarith
  have map_zeta_ratio_inv_action : σ' * G ^ 32 ≤ Z := by
    calc σ' * G ^ 32 ≤ σ' ^ 2 * G ^ 32 := mul_le_mul_of_nonneg_right h_loc_11807 (h_lt_1250 32).le
      _ ≤ σ' ^ 2 * G ^ 32 * P := le_mul_of_one_le_right (by positivity) (by linarith)
  have determinant_product_equations_of_fintype : σ' * G ^ 24 ≤ σ' * G ^ 32 := mul_le_mul_of_nonneg_left (hlo_167 24 32 (by norm_num)) h_le_6533.le
  have unit_equation_ratio_height_le : G ^ 20 ≤ σ' * G ^ 32 := (hlo_167 20 32 (by norm_num)).trans (h_le_1516 32)
  have four_tuple_coordinates : σ' ^ 2 * G ^ 16 * P ≤ Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlo_167 16 32 (by norm_num)) (by positivity)) hP0.le
  have h_loc_20711 : exists_pow_bound_entries + (bounded_degree_functions + G ^ 20 + 2000 * S * (2 * S / o)) ≤ 500000 * Z := by
    rw [h_le_8379]
    linarith
  have h_le_1610 : 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) ≤ Λ := by
    have hb1 : 1 ≤ σ' * G * T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hσ continuous_matrix_eq) (by linarith)
    have h1 : (σ' * G * T) ^ (3 * c₁ + 100) ≤ Λ := le_trans (pow_le_pow_right₀ hb1 hc) hΛ
    rw [mul_pow, mul_pow] at h1
    have e1 : σ' ^ 3 ≤ σ' ^ (3 * c₁ + 100) := pow_le_pow_right₀ hσ (by omega)
    have e2 : G ^ 40 ≤ G ^ (3 * c₁ + 100) := hlo_167 _ _ (by omega)
    have spe_100 : 10 ^ 12 * P ^ 3 ≤ T ^ (3 * c₁ + 100) := by
      have e : T ^ (3 * c₁ + 100) = T ^ 70 * P ^ 3 := by
        rw [h_arg_7160, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      have h_le_7608 : (10 : ℝ) ^ 12 ≤ T ^ 70 :=
        calc (10 : ℝ) ^ 12 ≤ 100 ^ 70 := by norm_num
          _ ≤ T ^ 70 := pow_le_pow_left₀ (by norm_num) hT 70
      exact mul_le_mul_of_nonneg_right h_le_7608 (by positivity)
    calc 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) = σ' ^ 3 * G ^ 40 * (10 ^ 12 * P ^ 3) := by ring
      _ ≤ σ' ^ (3 * c₁ + 100) * G ^ (3 * c₁ + 100) * T ^ (3 * c₁ + 100) :=
          mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) spe_100 (by positivity) (by positivity)
      _ ≤ Λ := h1
  have h_loc_24386 : 0 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by positivity
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) h_le_1610
  have trace_bound_of_entry_bounds : exists_pow_bound_entries / (K * Λ) + (bounded_degree_functions + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) ≤ 1 / 100 := by
    rw [← add_div]
    have h_le_72 : K * Λ = Λ / (den * P ^ 2) := by
      rw [hK, ho]
      field_simp
    rw [h_le_72, div_div_eq_mul_div, div_le_iff₀ h_le_3902]
    calc (exists_pow_bound_entries + (bounded_degree_functions + G ^ 20 + 2000 * S * (2 * S / o))) * (den * P ^ 2)
        ≤ (500000 * Z) * (den * P ^ 2) := mul_le_mul_of_nonneg_right h_loc_20711 (by positivity)
      _ ≤ (500000 * Z) * (85 * σ' * G ^ 8 * P ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden (by positivity)) (by positivity)
      _ = 42500000 * (σ' ^ 3 * G ^ 40 * P ^ 3) := by rw [h_arg_9428]; ring
      _ ≤ 1 / 100 * Λ := by linarith
  have h_loc_20991 : sh ≤ 1 / 50 := by
    have h1 : P⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (T + 1) ^ 2 * (1 + T) / Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ h_le_3902]
      have h3 : (T + 1) ^ 2 * (1 + T) ≤ 8 * T ^ 3 := by
        have h4 : (T + 1) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        calc (T + 1) ^ 2 * (1 + T) = (T + 1) ^ 3 := by ring
          _ ≤ (2 * T) ^ 3 := h4
          _ = 8 * T ^ 3 := by ring
      have h5 : T ^ 3 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by
        calc T ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ adj_101.le h_loc_6248 3
          _ ≤ σ' ^ 3 * G ^ 40 * P ^ 3 :=
            le_mul_of_one_le_left (by positivity)
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσ) (one_le_pow₀ continuous_matrix_eq))
      linarith
    linarith
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.BlockLogBounds
