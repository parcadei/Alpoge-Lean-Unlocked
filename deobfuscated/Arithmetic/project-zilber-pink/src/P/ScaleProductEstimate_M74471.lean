module
public import P.AdmissibleScaleOfLe_M09968
public import P.CubicScaleBound_M52348

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1.GaloisWeights
open com_125.LogarithmicSums_1

theorem scale_product_estimate {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T ^ 3)
    (hD1 : 1 ≤ D) (h_ne_zero_173 : 0 ≤ H) (hH : H ≤ 2 * T ^ 41)
    (h_loc_20842 : D * T ^ (12 * cS + 265) ≤ 2 * Q) (h_mem_1589 : Q ≤ 2 * U * T ^ 41) (h_mem_1629 : U * T ^ 41 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have adj_101 : (0:ℝ) < T := by linarith
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have ten_101 : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ pol_110 hab
  have h_loc_6554 : (0:ℝ) < T ^ 41 := pow_pos adj_101 _
  have hsq : H ^ 2 ≤ 4 * T ^ 82 := by
    have e : 4 * T ^ 82 = (2 * T ^ 41) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ h_ne_zero_173 hH 2
  have hlo_102 : D * T ^ (12 * cS + 224) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 265) ≤ 4 * U * T ^ 41 := by linarith
    have hsplit : T ^ (12 * cS + 265) = T ^ (12 * cS + 224) * T ^ 41 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 h_loc_6554
  have h_loc_10578 : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 224) := by positivity
    linarith
  have h_loc_24503 : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 41 := mul_le_mul_of_nonneg_left (one_le_pow₀ pol_110) h_loc_10578
    linarith
  have h_le_447 : (0:ℝ) ≤ T ^ 3 := by positivity
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T ^ 3 * (2 * T ^ 41) := by
      rcases le_total 0 P with hP0 | hP0
      · exact mul_le_mul hP hH h_ne_zero_173 h_le_447
      · have : P * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP0 h_ne_zero_173
        have : 0 ≤ T ^ 3 * (2 * T ^ 41) := by positivity
        linarith
    have h2 : P * H * D * T ^ 41 ≤ T ^ 3 * (2 * T ^ 41) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 85 ≤ T ^ (12 * cS + 265) := by
      have e : T ^ (12 * cS + 265) = T ^ 85 * T ^ (12 * cS + 180) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) :=
        le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using ten_101 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos adj_101 85).le
      linarith
    have h4 : D * (4 * T ^ 85) ≤ D * T ^ (12 * cS + 265) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T ^ 3 * (2 * T ^ 41) * D * T ^ 41 = 2 * (D * T ^ 85) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 82) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have h_lt_382 : 16 * T ^ (82 + 3 * cS) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (82 + 3 * cS) * T ^ (9 * cS + 142) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) :=
        le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using ten_101 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos adj_101 (82 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (82 + 3 * cS)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left h_lt_382 hD0
    have e : D * (4 * T ^ 82) * T ^ (3 * cS) = 4 * (D * T ^ (82 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (82 + 3 * cS)) = 16 * (D * T ^ (82 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_loc_20087 : 0 ≤ D * H ^ 2 := by positivity
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T ^ 3 * (D * (4 * T ^ 82)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) h_loc_20087 (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos adj_101 (4 * (3 * cS + 30) + 4)).le
    have h_le_83 : 64 * T ^ (12 * cS + 209) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (12 * cS + 209) * T ^ 15 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 15 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using ten_101 1 15 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos adj_101 (12 * cS + 209)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 209)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left h_le_83 hD0
    have e : 4 * T ^ 3 * (D * (4 * T ^ 82)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 209)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 209 = 12 * cS + 124 + 85 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 209)) = 64 * (D * T ^ (12 * cS + 209)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ pol_110)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, h_loc_24503⟩

theorem ultrascale_power_estimate_1 {T β h_arg_3051 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ β) (h_loc_13118 : 1 ≤ h_arg_3051)
    (hq : h_arg_3051 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ q)
    (h_loc_3603 : Real.log q ≤ T) (hP : P ≤ T ^ 3) (hτ : β⁻¹ ≤ τ)
    (h_le_3732 : T ^ 41 ≤ h) (h_loc_110 : (h : ℝ) ≤ 2 * T ^ 41) :
    ∃ block_diagonal_sum h_mem_213 : ℕ, 1 ≤ block_diagonal_sum ∧ 1 ≤ h_mem_213 ∧ (h_mem_213 : ℝ) * T ^ 41 ≤ q ∧ (q : ℝ) ≤ 2 * block_diagonal_sum * T ^ (12 * cS + 265) ∧
      P * h * block_diagonal_sum * T ^ 41 ≤ q ∧
      h_arg_3051 * (β * T ^ 3) ^ cS ≤ ((block_diagonal_sum * h ^ 2 : ℕ) : ℝ) ∧ ((block_diagonal_sum * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ h_mem_213 ∧
      4 * P * ((block_diagonal_sum * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * h_mem_213 ∧
      4 * h_arg_3051 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((block_diagonal_sum * h ^ 2 : ℕ) : ℝ) ∧
      h_arg_3051 * (β * T) ^ ch ≤ (h_mem_213 : ℝ) ∧ (h_mem_213 : ℝ) ≤ Real.exp T ∧
      h_arg_3051 * (β * T) ^ ch ≤ ((block_diagonal_sum * h ^ 2 : ℕ) : ℝ) ∧ ((block_diagonal_sum * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * h_arg_3051 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * h_mem_213 ∧
      10 * h_arg_3051 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((block_diagonal_sum * h ^ 2 : ℕ) : ℝ) ∧
      10 * h_arg_3051 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      (h_mem_213 : ℝ) ≤ q ∧ ((block_diagonal_sum * h ^ 2 : ℕ) : ℝ) ≤ q := by
  have adj_101 : (0:ℝ) < T := by linarith
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have h_lt_528 : (0:ℝ) < h_arg_3051 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3 =
      (12 * cS + 265) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 265 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  clear_value k E
  have h_le_1699 : 1 ≤ β := le_trans (one_le_pow₀ pol_110) hβ
  clear hβ
  have h_loc_17789 : T ≤ β * T := le_mul_of_one_le_left adj_101.le h_le_1699
  have h_le_7586 : β ≤ β * T := le_mul_of_one_le_right (by linarith) pol_110
  set B := β * T with hB
  clear_value B
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have h_le_3144 : 100 ≤ B := by linarith
  have h_loc_14001 : 1 ≤ B ^ E := one_le_pow₀ hB1
  have h_mem_1604 : 0 < T ^ k := pow_pos adj_101 _
  have h_loc_11711 : 0 < T ^ 41 := pow_pos adj_101 _
  set Q : ℝ := (q : ℝ) with hQ
  clear_value Q
  have h_le_1278 : h_arg_3051 * T ^ k * T ^ 41 * B ^ E ≤ Q := by
    calc h_arg_3051 * T ^ k * T ^ 41 * B ^ E ≤ h_arg_3051 * B ^ k * B ^ 41 * B ^ E := by gcongr
      _ = h_arg_3051 * B ^ (k + 41 + E) := by rw [pow_add, pow_add]; ring
      _ ≤ Q := hq
  clear hq
  have h_mem_811 : T ^ k * T ^ 41 ≤ Q := by
    have : T ^ k * T ^ 41 ≤ h_arg_3051 * T ^ k * T ^ 41 * B ^ E := by
      have h1 : (1:ℝ) ≤ h_arg_3051 * B ^ E := by nlinarith
      nlinarith [mul_pos h_mem_1604 (pow_pos adj_101 41)]
    linarith
  have h_loc_6554 : (1:ℝ) ≤ T ^ 41 := one_le_pow₀ pol_110
  have h_ne_zero_368 : 0 < Q := by nlinarith [mul_pos h_mem_1604 (pow_pos adj_101 41)]
  set block_diagonal_sum := ⌈Q / T ^ k⌉₊ with h_loc_1639
  set h_mem_213 := ⌊Q / T ^ 41⌋₊ with h_loc_3196
  have h_le_3701 : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ h_mem_1604]; nlinarith
  have hD1 : Q / T ^ k ≤ block_diagonal_sum := Nat.le_ceil _
  have analytic_norm_bound_eq : (block_diagonal_sum : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_loc_21159 : Q ≤ block_diagonal_sum * T ^ k := by rw [div_le_iff₀ h_mem_1604] at hD1; linarith
  have h_loc_20842 : (block_diagonal_sum : ℝ) * T ^ k ≤ 2 * Q := by
    have : (block_diagonal_sum : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (block_diagonal_sum : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have h_le_5669 : T ^ 41 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ pol_110 (by omega)
  have h_le_8766 : 2 ≤ Q / T ^ 41 := by
    rw [le_div_iff₀ h_loc_11711]
    have h2 : (2:ℝ) ≤ T ^ 2 := by nlinarith
    have : T ^ 41 * 2 ≤ T ^ 41 * T ^ 2 := mul_le_mul_of_nonneg_left h2 h_loc_11711.le
    linarith
  have dedekind_valuation : (h_mem_213 : ℝ) ≤ Q / T ^ 41 := Nat.floor_le (by positivity)
  have double_le_scaled_pow : Q / T ^ 41 < h_mem_213 + 1 := Nat.lt_floor_add_one _
  have h_mem_1629 : (h_mem_213 : ℝ) * T ^ 41 ≤ Q := by rw [le_div_iff₀ h_loc_11711] at dedekind_valuation; linarith
  have h_mem_1589 : Q ≤ 2 * h_mem_213 * T ^ 41 := by
    have : Q / T ^ 41 ≤ 2 * h_mem_213 := by linarith
    rw [div_le_iff₀ h_loc_11711] at this; linarith
  have h_loc_18968 : (1 : ℝ) ≤ block_diagonal_sum := by linarith
  have h_loc_22274 : (1 : ℝ) ≤ h_mem_213 := by linarith
  have hD0 : (0:ℝ) < block_diagonal_sum := by linarith
  have log_height_linear_family : (0 : ℝ) ≤ h := by positivity
  have h_loc_5160 : (1 : ℝ) ≤ T ^ 82 := one_le_pow₀ pol_110
  have h_le_7972 : T ^ 82 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 82 = (T ^ 41) ^ 2 := by rw [← pow_mul]
    rw [e]; exact pow_le_pow_left₀ h_loc_11711.le h_le_3732 2
  have h_loc_5345 : (block_diagonal_sum : ℝ) ≤ block_diagonal_sum * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_trans h_loc_5160 h_le_7972) hD0.le; linarith
  have h_loc_22259 : 0 ≤ h_arg_3051 * B ^ E := by positivity
  have h_loc_10070 : h_arg_3051 * B ^ E ≤ block_diagonal_sum := by
    have h0 : h_arg_3051 * B ^ E ≤ h_arg_3051 * B ^ E * T ^ 41 := by
      have := mul_le_mul_of_nonneg_left h_loc_6554 h_loc_22259; linarith
    have h1 : h_arg_3051 * B ^ E * T ^ 41 * T ^ k ≤ block_diagonal_sum * T ^ k := by
      have e : h_arg_3051 * B ^ E * T ^ 41 * T ^ k = h_arg_3051 * T ^ k * T ^ 41 * B ^ E := by ring
      linarith
    have h2 := le_of_mul_le_mul_right h1 h_mem_1604
    linarith
  have polynomial_relation_iff : (2 : ℝ) * T ^ 41 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ pol_110 (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this h_loc_11711.le
    linarith
  have h_loc_3105 : h_arg_3051 * B ^ E ≤ h_mem_213 := by
    have h1 : h_arg_3051 * B ^ E * (2 * T ^ 41) ≤ h_arg_3051 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left polynomial_relation_iff h_loc_22259
    have h2 : h_arg_3051 * B ^ E * (2 * T ^ 41) ≤ h_mem_213 * (2 * T ^ 41) := by
      have e : h_arg_3051 * B ^ E * (T ^ k * T ^ 41) = h_arg_3051 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (h_mem_213 : ℝ) * (2 * T ^ 41) = 2 * h_mem_213 * T ^ 41 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h_loc_24363 : h_arg_3051 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 41) pol_110] : (1:ℝ) ≤ 2 * T ^ 41) polynomial_relation_iff
    have := mul_le_mul_of_nonneg_left h1 h_loc_22259
    have e : h_arg_3051 * B ^ E * (T ^ k * T ^ 41) = h_arg_3051 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((block_diagonal_sum * h ^ 2 : ℕ) : ℝ) = block_diagonal_sum * (h : ℝ) ^ 2 := by push_cast; ring
  have h_le_4664 : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := cubic_scale_bound hT h_le_1699 hB hτ h_loc_13118 h_le_4664 h_loc_3105
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := cubic_scale_bound hT h_le_1699 hB hτ h_loc_13118 h_le_4664 (le_trans h_loc_10070 h_loc_5345)
  obtain ⟨-, -, -, integer_ring_criterion_of_saturation⟩ := cubic_scale_bound hT h_le_1699 hB hτ h_loc_13118 h_le_4664 h_loc_24363
  rw [hk] at h_loc_20842
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248⟩ := scale_product_estimate (H := (h : ℝ)) hT hP h_loc_18968 log_height_linear_family h_loc_110 h_loc_20842 h_mem_1589 h_mem_1629
  have h_loc_19629 : Q ≤ Real.exp T := (Real.log_le_iff_le_exp h_ne_zero_368).1 h_loc_3603
  refine ⟨block_diagonal_sum, h_mem_213, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast h_loc_18968, by exact_mod_cast h_loc_22274, h_mem_1629, ?_, u1, evr_100, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, def_100, a2, h_loc_20248.trans h_loc_19629, blm_100,
    u4.trans (h_loc_20248.trans h_loc_19629), le_one_sub_inv_mul, par_102, integer_ring_criterion_of_saturation, h_loc_20248, u4.trans h_loc_20248⟩
  have := mul_pos hD0 h_mem_1604
  linarith


theorem finite_scale_distance_bound {T β Λ d extension_set_of_finset : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hΛ : (β * T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ T) (h_loc_15926 : 0 ≤ extension_set_of_finset) (extension_size_le : extension_set_of_finset ≤ T) :
    d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) ∧
    N * (β * T ^ ch) + extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) := by
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := finite_scale_polynomial_bound (ch := ch + 2) (cS := cS) (N := N) hT hβ hΛ hN1 hN
  have adj_101 : (0:ℝ) < T := by linarith
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have hR1 : (1:ℝ) ≤ T ^ ch := one_le_pow₀ pol_110
  have h_loc_4634 : T ^ ch ≤ T ^ (ch + 2) := pow_le_pow_right₀ pol_110 (by omega)
  have hTR : T * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 := by
    have e1 : T ^ (ch + 2) = T * T * T ^ ch := by rw [pow_add]; ring
    have h2 : (2:ℝ) ≤ T * T ^ ch := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ T - 1) (by linarith : (0:ℝ) ≤ T * T ^ ch - 2)]
  have hdR : d * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 :=
    (mul_le_mul_of_nonneg_right hd (by linarith)).trans hTR
  have hcR : extension_set_of_finset * (T ^ ch + 2) ≤ 2000 * (T ^ (ch + 2) + 2) :=
    (mul_le_mul_of_nonneg_right extension_size_le (by linarith)).trans (hTR.trans (by linarith))
  have lie_103 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have he0 : (0:ℝ) < (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hx : (0:ℝ) < 2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hL : Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) :=
    Real.log_le_log hx (div_le_div_of_nonneg_right (by nlinarith) he0.le)
  have h_lt_325 : 0 ≤ Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ pol_110)
  have hX : N * (β * T ^ ch) + extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    have p1 : (N : ℝ) * (β * T ^ ch) ≤ N * (β * T ^ (ch + 2)) := by gcongr
    have p2 : extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤
        2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
      have hNN : (0:ℝ) ≤ N * N := by positivity
      calc extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
          = (extension_set_of_finset * (T ^ ch + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_right hcR (mul_nonneg hNN h_lt_325)
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hNN) (by positivity)
        _ = _ := by ring
    linarith
  have h_loc_24386 : 0 ≤ N * (β * T ^ ch) + extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := add_nonneg (by positivity) (mul_nonneg (by positivity) h_lt_325)
  have h_le_4383 : d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) ≤
      8 * (N * (T ^ (ch + 2) + 2)) * N ^ 3 * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by
    calc d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)))
        = (8 * N * N ^ 3) * (d * (T ^ ch + 2)) * (N * (β * T ^ ch) + extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ ch) + extension_set_of_finset * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR (by positivity)) h_loc_24386
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  refine ⟨(div_le_div_of_nonneg_right h_le_4383 (by positivity)).trans t1, t2, matrix_submodule_bound_combined, ?_, hX.trans valuation_of_lie_reduction_1⟩
  have : 2 * ((N : ℝ) * (T ^ ch + 2)) ≤ 2 * (N * (T ^ (ch + 2) + 2)) := by gcongr
  exact this.trans integral_base_of_positive_level

end com_125.Field.Quantitative_1.GaloisWeights
