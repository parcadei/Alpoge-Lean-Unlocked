module
public import P.LocalExponentSumSubCorrection_M52190
public import P.IndexedPresentationEstimate_M79081
public import P.ExistsSmallStepParameters_M10694
public import P.LogPowEventuallyLeSelf_M92776
public import P.FiltrationScaleEstimate_M66152
public import P.PairedUltrascaleData_M10090

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102

set_option maxHeartbeats 800000 in
theorem length_le_log (c c' block_matrix_complexity_bound cH : ℕ) (hc : 1 ≤ c) :
    ∃ D : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ P : PairedUltrascaleData c c' block_matrix_complexity_bound cH m, P.ℓ ≤ D * Real.log m := by
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = c + c' + 3 := ⟨_, rfl⟩
  obtain ⟨derivation_pairing, h_loc_2699⟩ : ∃ n : ℕ, n = 2 * a + 6 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c' + block_matrix_complexity_bound + 1 := ⟨_, rfl⟩
  obtain ⟨h_le_4317, h_le_1006⟩ : ∃ n : ℕ, n = 4 * (A + 1) + A * cH + c' * block_matrix_complexity_bound + c' + block_matrix_complexity_bound := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (h_le_4317 + A) * (c' + block_matrix_complexity_bound + cH) := ⟨_, rfl⟩
  obtain ⟨TorsionUniformization_1, hBg⟩ : ∃ n : ℕ, n = W + h_le_4317 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨Z, int_109⟩ : ∃ n : ℕ, n = A * cH + A := ⟨_, rfl⟩
  obtain ⟨PolarizedPeriodData, h_loc_11024⟩ : ∃ n : ℕ, n = (TorsionUniformization_1 + A) * 20 + Z + 1 := ⟨_, rfl⟩
  obtain ⟨rational_subspace_weight_condition, h_loc_11725⟩ : ∃ n : ℕ, n = PolarizedPeriodData + 1 + W := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ n : ℕ, n = derivation_pairing * rational_subspace_weight_condition := ⟨_, rfl⟩
  obtain ⟨b, noe_100⟩ : ∃ n : ℕ, n = derivation_pairing * W := ⟨_, rfl⟩
  obtain ⟨lie_word_bound_condition, hKC⟩ : ∃ n : ℕ, n = 4 * M + b + 4 := ⟨_, rfl⟩
  obtain ⟨polynomial_ideal_point_set_condition, h_exists_127⟩ : ∃ n : ℕ, n = derivation_pairing * (PolarizedPeriodData + 1) + lie_word_bound_condition * (a + 1) + M + b + a + 3 := ⟨_, rfl⟩
  have polynomial_condition_6 : (h_le_4317 + 1) * c' ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have polynomial_compatibility_6 : (h_le_4317 + 1) * block_matrix_complexity_bound ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_le_7011 : (h_le_4317 + A) * cH ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_le_445 : derivation_pairing ≤ polynomial_ideal_point_set_condition := le_trans (Nat.le_mul_of_pos_right derivation_pairing (by omega : 0 < PolarizedPeriodData + 1)) (by omega)
  have hA1 : 1 ≤ A := by omega
  obtain ⟨x₀, hx₀⟩ := exists_bounded_prime_filtration_1
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 ((log_pow_eventually_le_self (polynomial_ideal_point_set_condition : ℝ) c).and
    (Filter.eventually_ge_atTop (⌈x₀⌉₊ + 8 * c + c' + 200)))
  refine ⟨polynomial_ideal_point_set_condition, m₀, fun m hm => ?_⟩
  obtain ⟨hlc, hmN⟩ := hm₀ m hm
  have h_le_4897 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have h_loc_24253 : x₀ ≤ m := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ m))
  have h_loc_21483 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have h_loc_4755 : c' ≤ m := by omega
  have hu1 : (1 : ℝ) ≤ m := by linarith
  have hu0 : (0 : ℝ) < m := by linarith
  have h_mem_1506 : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have h_lt_89 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have h_le_2858 : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ derivation_pairing := ⟨_, rfl⟩
  have pol_110 : 1 ≤ T := by rw [hT]; exact h_mem_1506 derivation_pairing
  have adj_101 : 0 < T := by linarith
  have h_le_3913 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ pol_110 h
  have h_loc_18580 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos adj_101 n
  have h_loc_24860 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ pol_110
  have h_loc_1774 : ∀ n : ℕ, n ≤ derivation_pairing → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact h_le_2858 n derivation_pairing h
  have par_101 : (m : ℝ) * m = (m : ℝ) ^ 2 := by ring
  have h_loc_24987 : (m : ℝ) ≤ T := by simpa using h_loc_1774 1 (by omega)
  have h_le_7171 : 200 ≤ T := by linarith
  have h_loc_14343 : (m : ℝ) ^ 2 ≤ T := h_loc_1774 2 (by omega)
  have h_loc_2293 : (m : ℝ) ^ 3 ≤ T := h_loc_1774 3 (by omega)
  have h_loc_24689 : 2 * (m : ℝ) ≤ T := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) hu0.le
    linarith
  have h_le_4291 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by simpa using h_le_3913 1 n h
  obtain ⟨q, hqp, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := Nat.exists_prime_lt_and_le_two_mul (m ^ a) (pow_ne_zero _ (by omega))
  have h_ne_zero_835 : (m : ℝ) ^ a < q := by exact_mod_cast tangent_size_one_of_height_axioms
  have h_loc_20234 : (q : ℝ) ≤ 2 * (m : ℝ) ^ a := by exact_mod_cast rat_norm_inv_two_le_one
  have tan_101 : (0 : ℝ) < q := lt_trans (h_lt_89 a) h_ne_zero_835
  have hua : (m : ℝ) ≤ (m : ℝ) ^ a := by simpa using h_le_2858 1 a (by omega)
  have h_loc_10071 : (m : ℝ) ≤ q := hua.trans h_ne_zero_835.le
  have h_le_607 : (q : ℝ) ≤ (m : ℝ) ^ (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) (h_lt_89 a).le
    rw [pow_succ]; linarith
  have h_loc_17165 : (q : ℝ) ≤ T := h_le_607.trans (h_loc_1774 _ (by omega))
  have h_loc_3901 : (1 : ℝ) ≤ q := by linarith
  have h_le_7927 : ∀ i j : ℕ, i ≤ j → (q : ℝ) ^ i ≤ (q : ℝ) ^ j := fun i j h => pow_le_pow_right₀ h_loc_3901 h
  have hq3 : Real.exp 1 ≤ q := by have := Real.exp_one_lt_d9; linarith
  have h_le_5005 : 0 ≤ Real.log q := Real.log_nonneg h_loc_3901
  have h_le_5988 : Real.log q ≤ ((a + 1 : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log tan_101 h_le_607
    rwa [Real.log_pow] at this
  have h_loc_5751 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  obtain ⟨η, L, K, hlt_103, h_le_900, h_le_7873, h_mem_151, h_loc_306, h_loc_3603, h_arg_9554, h_le_8677, hKL, htop, h_le_6030, h_le_363⟩ :=
    exists_small_step_parameters c c' a (by omega) (by omega) h_le_4897 h_loc_24689 h_ne_zero_835 h_loc_20234
  have h_loc_1940 : 0 < Real.exp (L * η) := Real.exp_pos _
  have h_loc_5482 : Real.exp (L * η) ≤ q := by
    have h1 : (1 : ℝ) - 1 / T ≤ 1 := by have : 0 < 1 / T := one_div_pos.2 adj_101; linarith
    have := mul_le_mul_of_nonneg_left h1 tan_101.le
    linarith
  have h_le_4120 : Real.exp (L * η) ≤ T := h_loc_5482.trans h_loc_17165
  have h_le_3155 : (K : ℝ) ≤ T := h_le_363.trans (h_loc_1774 _ (by omega))
  have h_le_6527 : Real.exp (K * η) ≤ T := h_le_6030.trans (h_loc_1774 _ (by omega))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (polynomial_ideal_point_set_condition : ℝ) * Real.log m := ⟨_, rfl⟩
  have h_loc_13096 : ∀ N : ℕ, N ≤ polynomial_ideal_point_set_condition → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have h_loc_22226 : ∀ N : ℕ, N ≤ polynomial_ideal_point_set_condition → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) h_loc_5751).trans (h_loc_13096 N h)
  have h_le_7047 : 2 ≤ ℓ := by have := h_loc_22226 2 (by omega); push_cast at this; linarith
  have h_le_7570 : 1 ≤ ℓ := by linarith
  have h_ne_zero_134 : 0 ≤ ℓ := by linarith
  have h_loc_21553 : (M : ℝ) + b + 1 ≤ ℓ := by have := h_loc_22226 (M + b + 1) (by omega); push_cast at this; linarith
  have h_cont_3 : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have h_le_3900 : ℓ ≤ ℓ ^ c := le_self_pow₀ h_le_7570 (by omega)
  have h_ne_zero_152 : ℓ ≤ m := h_le_3900.trans h_cont_3
  have h_loc_25018 : 0 ≤ ℓ ^ c := pow_nonneg h_ne_zero_134 c
  have h_le_1294 : Real.log q ≤ ℓ := h_le_5988.trans (h_loc_13096 _ (by omega))
  have h_loc_3903 : Real.log T ≤ ℓ := by rw [hT, Real.log_pow]; exact h_loc_13096 derivation_pairing h_le_445
  have h_loc_3435 : T ^ PolarizedPeriodData = T ^ ((TorsionUniformization_1 + A) * 20) * T ^ Z * T := by rw [h_loc_11024, pow_succ, pow_add]
  have hxx : 4 / (T ^ Z)⁻¹ + 8 ≤ T ^ PolarizedPeriodData := by
    rw [div_inv_eq_mul, h_loc_3435]
    have h3 : T ^ Z * 200 ≤ T ^ Z * T := mul_le_mul_of_nonneg_left h_le_7171 (h_loc_18580 Z).le
    have h4 := mul_le_mul_of_nonneg_right (h_loc_24860 ((TorsionUniformization_1 + A) * 20)) (mul_pos (h_loc_18580 Z) adj_101).le
    have h5 := h_loc_24860 Z
    linarith
  obtain ⟨ω, lo, h_le_1780, h_le_3419, h_loc_5707, h_loc_12752, hΛ⟩ :=
    hx₀ (T ^ PolarizedPeriodData) (h_loc_24253.trans (h_loc_24987.trans (h_le_4291 PolarizedPeriodData (by omega)))) (T ^ Z)⁻¹
      (inv_pos.2 (h_loc_18580 Z)) (inv_le_one_of_one_le₀ (h_loc_24860 Z)) hxx
  have h_le_2788 : T ^ TorsionUniformization_1 ≤ (lo : ℝ) := by
    have h1 := h_le_3913 (TorsionUniformization_1 + 1) PolarizedPeriodData (by omega)
    rw [pow_succ] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ T) (h_loc_18580 TorsionUniformization_1).le
    have h3 := h_loc_24860 TorsionUniformization_1
    linarith
  have h_loc_15727 : (1 : ℝ) ≤ lo := (h_loc_24860 TorsionUniformization_1).trans h_le_2788
  have h_loc_12477 : 2 * (lo : ℝ) ≤ T ^ (PolarizedPeriodData + 1) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ T) (h_loc_18580 PolarizedPeriodData).le
    linarith
  have h_loc_3706 : Real.log (2 * (lo : ℝ)) ≤ ℓ := by
    have h1 : Real.log (2 * (lo : ℝ)) ≤ Real.log (T ^ (PolarizedPeriodData + 1)) := Real.log_le_log (by linarith) h_loc_12477
    rw [hT, ← pow_mul, Real.log_pow] at h1
    exact h1.trans (h_loc_13096 _ (by omega))
  have h_le_1610 : T ^ ((TorsionUniformization_1 + A) * 20) ≤ ω.Λ := by
    have hz := (h_loc_18580 Z).ne'
    have e1 : (T ^ Z)⁻¹ * T ^ PolarizedPeriodData / 40 = T ^ ((TorsionUniformization_1 + A) * 20) * T * ((T ^ Z)⁻¹ * T ^ Z) / 40 := by
      rw [h_loc_3435]; ring
    rw [inv_mul_cancel₀ hz, mul_one] at e1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (40 : ℝ) ≤ T) (h_loc_18580 ((TorsionUniformization_1 + A) * 20)).le
    linarith
  have hP1 : (T ^ h_le_4317 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_le_3913 _ _ polynomial_condition_6
  have hP2 : (T ^ h_le_4317 * T) ^ block_matrix_complexity_bound ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_le_3913 _ _ polynomial_compatibility_6
  have h_loc_4302 : (T ^ h_le_4317 * T ^ A) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact h_le_3913 _ _ h_le_7011
  have h_le_5277 : T ^ W ≤ T ^ TorsionUniformization_1 := h_le_3913 _ _ (by omega)
  have h_le_1835 : T ^ W ≤ (lo : ℝ) := h_le_5277.trans h_le_2788
  have h_le_3920 : T ^ W ≤ ω.Λ := h_le_5277.trans ((h_le_3913 _ _ (by omega)).trans h_le_1610)
  have h_le_4611 : 1 ≤ T ^ W := h_loc_24860 W
  have h_loc_20903 : T ^ rational_subspace_weight_condition = (m : ℝ) ^ M := by rw [hT, ← pow_mul, hM]
  have h_loc_13928 : ∀ X : ℝ, 0 ≤ X → X ≤ T ^ W → 2 * (lo : ℝ) * X ≤ (q : ℝ) ^ M := fun X h_loc_24386 hX =>
    mul_le_pow_of_scale_identity pol_110 hu0.le h_loc_10071 h_loc_12477 (by rw [← h_loc_11725, h_loc_20903]) h_loc_24386 hX
  obtain ⟨level_1, h_arg_14757⟩ : ∃ n : ℕ, n = M + ⌈ℓ ^ c⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ n : ℕ, n = M * (2 * m + 1) + 2 * m + level_1 + b := ⟨_, rfl⟩
  have h_loc_18334 : ∀ X : ℝ, 0 ≤ X → X ≤ (T ^ W) ^ (2 * m + 1) →
      (2 * (lo : ℝ)) ^ (2 * m) * X ≤ (q : ℝ) ^ k := fun X h_loc_24386 hX =>
    mul_le_pow_of_exponent_bound pol_110 hu0.le h_loc_10071 h_loc_3901 (by linarith) h_loc_12477 (by rw [← h_loc_11725, h_loc_20903]) h_loc_24386 hX (by omega)
  have h_loc_16787 : (T ^ h_le_4317 * T) ^ block_matrix_complexity_bound ≤ (q : ℝ) ^ b := by
    calc (T ^ h_le_4317 * T) ^ block_matrix_complexity_bound ≤ T ^ W := hP2
      _ = (m : ℝ) ^ b := by rw [hT, ← pow_mul, noe_100]
      _ ≤ (q : ℝ) ^ b := pow_le_pow_left₀ hu0.le h_loc_10071 b
  have h_loc_19755 : Real.exp (ℓ ^ c) ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := by
    calc Real.exp (ℓ ^ c) ≤ Real.exp (⌈ℓ ^ c⌉₊ : ℝ) := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈ℓ ^ c⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le hq3 _
  have hceil : (⌈ℓ ^ c⌉₊ : ℝ) < ℓ ^ c + 1 := Nat.ceil_lt_add_one h_loc_25018
  have h_loc_23798 : (k : ℝ) ≤ (lie_word_bound_condition : ℝ) * m := by
    rw [hk, h_arg_14757, hKC]
    push_cast
    have h1 : ((2 * M + b + 1 : ℕ) : ℝ) ≤ ((2 * M + b + 1 : ℕ) : ℝ) * m :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    push_cast at h1
    linarith
  have h_le_7836 : (k : ℝ) * Real.log q ≤ (m : ℝ) * ℓ ^ 2 := by
    calc (k : ℝ) * Real.log q ≤ ((lie_word_bound_condition : ℝ) * m) * (((a + 1 : ℕ) : ℝ) * Real.log m) :=
          mul_le_mul h_loc_23798 h_le_5988 h_le_5005 (by positivity)
      _ = (m : ℝ) * (((lie_word_bound_condition * (a + 1) : ℕ) : ℝ) * Real.log m) := by push_cast; ring
      _ ≤ (m : ℝ) * ℓ := mul_le_mul_of_nonneg_left (h_loc_13096 _ (by omega)) hu0.le
      _ ≤ (m : ℝ) * ℓ ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ h_le_7570 (by norm_num)) hu0.le
  have h_loc_24330 : (k : ℝ) * Real.log q ≤ T := by
    have h1 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_ne_zero_134 h_ne_zero_152 2
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have h3 : (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 := by ring
    linarith only [h_le_7836, h2, h3, h_loc_2293]
  have hnb : ((level_1 + b : ℕ) : ℝ) * Real.log q ≤ ℓ ^ (c + 2) := by
    have h1 : ((level_1 + b : ℕ) : ℝ) ≤ ℓ * ℓ ^ c := by
      rw [h_arg_14757]; push_cast
      have := mul_le_mul_of_nonneg_right h_le_7047 h_loc_25018
      linarith
    calc ((level_1 + b : ℕ) : ℝ) * Real.log q ≤ (ℓ * ℓ ^ c) * ℓ :=
          mul_le_mul h1 h_le_1294 h_le_5005 (mul_nonneg h_ne_zero_134 h_loc_25018)
      _ = ℓ ^ (c + 2) := by ring
  have double_block_equiv_1 : Real.exp (L * η) ≤ 2 * (m : ℝ) ^ a := h_loc_5482.trans h_loc_20234
  have h_loc_1688 := (power_error_absorption (c := c) (c' := c') (h_le_4317 := h_le_4317) hu0.le h_loc_24987 (by linarith) h_loc_1940.le h_le_4120
    (mul_nonneg (Nat.cast_nonneg k) h_le_5005) h_loc_24330 h_ne_zero_134 (h_cont_3.trans h_loc_24987)).trans (h_le_3913 (c' + h_le_4317 + c + 5) TorsionUniformization_1 (by omega))
  have h_loc_13610 := scaled_product_le_mul (β := T ^ h_le_4317) (by linarith) hu0 (h_loc_18580 h_le_4317).le h_loc_1940.le double_block_equiv_1
    (h_loc_1774 (a + c + 2) (by omega))
  have h_le_6929 : (Real.exp (L * η) * (m : ℝ) ^ 2) ^ 2 ≤ T :=
    (scaled_square_le_pow (by linarith) h_loc_1940.le double_block_equiv_1).trans (le_of_eq (by rw [hT, h_loc_2699]))
  have h_loc_21059 : 8 * (c : ℝ) * m ≤ T := by
    have := mul_le_mul_of_nonneg_right h_loc_21483 hu0.le
    linarith
  have h_mem_1482 : 4 * ((m : ℝ) ^ 2 * (T ^ h_le_4317 * Real.exp (L * η) * (m : ℝ) ^ c)) ≤
      T ^ h_le_4317 * Real.exp (K * η) := by
    calc 4 * ((m : ℝ) ^ 2 * (T ^ h_le_4317 * Real.exp (L * η) * (m : ℝ) ^ c)) =
          T ^ h_le_4317 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (L * η)) := by ring
      _ ≤ T ^ h_le_4317 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (h_loc_18580 h_le_4317).le
  have h_loc_25213 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (lo : ℝ)) ≤ T := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (h_loc_3706.trans h_ne_zero_152) (by linarith : (0 : ℝ) ≤ 2 * m)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ m) (by positivity : (0 : ℝ) ≤ m * m)
    have h3 : (m : ℝ) * m * m = (m : ℝ) ^ 3 := by ring
    linarith
  have hle_120 : T ≤ T ^ TorsionUniformization_1 := h_le_4291 TorsionUniformization_1 (by omega)
  have h_loc_6344 : (T ^ A)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ adj_101 (h_le_4291 A hA1)
  have h_le_2088 : (T ^ h_le_4317)⁻¹ ≤ ((T ^ A)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (h_loc_18580 _) (h_le_3913 _ _ (by omega))
  have h_le_1289 : (T ^ TorsionUniformization_1 / (T ^ A)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact h_le_1610
  obtain ⟨sc, h_arg_14006, h_loc_15877, h_loc_24336, h_le_574, h_arg_8192, h_loc_9310, h_arg_5040, h_arg_8166⟩ := filtration_scale_estimate ω h_loc_12752 (by omega)
    h_loc_25213 (by linarith) hle_120 (inv_pos.2 (h_loc_18580 A)) h_loc_6344 (inv_pos.2 (h_loc_18580 h_le_4317)) h_le_2088 h_le_1289
  obtain ⟨sc₁, h_loc_14336, h_loc_17953, h_loc_24037, h_loc_7839, h_arg_2089, h_le_5345, h_arg_6609, h_loc_18984⟩ := filtration_scale_estimate ω h_loc_12752 le_rfl
    (by rw [Nat.cast_one, one_mul]; linarith) (by linarith) hle_120 (inv_pos.2 (h_loc_18580 A)) h_loc_6344
    (inv_pos.2 (h_loc_18580 h_le_4317)) h_le_2088 h_le_1289
  obtain ⟨g, h_lt_389, h_mem_1242, h_loc_8429⟩ : ∃ g : FiniteSetWithZeroAndFinset, g.β = T ^ h_le_4317 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ h_le_4317, η, K, h_loc_18580 h_le_4317, hlt_103, h_le_900⟩, rfl, rfl, rfl⟩
  have h_le_1680 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_le_4317 → (T ^ h_le_4317 * T₀) ^ j ≤ T ^ W →
      (T ^ Z)⁻¹ ≤ (T₀ ^ j)⁻¹ → AdmissibleScale j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    unfold AdmissibleScale
    rw [h_loc_8429, h_mem_1242, h_lt_389, h_arg_5040, h_arg_14006, h_arg_8166, Nat.floor_natCast]
    exact ⟨h_le_3155.trans h1, h_le_6527.trans h1, h2, h3.trans h_le_1835, h3.trans h_le_3920, rfl, h_loc_5707.indexed_presentation_estimate h4, le_rfl⟩
  have h_loc_2028 : ∀ j : ℕ, j ≤ A → (T ^ h_le_4317 * T) ^ j ≤ T ^ W → FiniteMeasureScaleBounds j sc g := fun j hj h3 => by
    unfold FiniteMeasureScaleBounds
    rw [h_le_574, h_lt_389, h_arg_8192, h_loc_24336]
    refine ⟨⟨inv_anti₀ (h_loc_18580 j) (h_le_3913 _ _ hj), le_rfl⟩, h_le_1680 j T le_rfl (h_le_3913 _ _ (by omega)) h3 ?_⟩
    exact inv_anti₀ (h_loc_18580 j) (h_le_3913 _ _ (by omega))
  have h_mem_380 : T ≤ T ^ A := h_le_4291 A hA1
  have h_le_2289 : (T ^ A) ^ cH ≤ T ^ h_le_4317 := by rw [← pow_mul]; exact h_le_3913 _ _ (by omega)
  have h_loc_22458 : AdmissibleScale cH sc g (T ^ A) :=
    h_le_1680 cH (T ^ A) h_mem_380 h_le_2289 h_loc_4302
      (inv_anti₀ (pow_pos (h_loc_18580 A) cH) (by rw [← pow_mul]; exact h_le_3913 _ _ (by omega)))
  have h_le_1094 : T ^ W ≤ (T ^ W) ^ (2 * m + 1) := le_self_pow₀ h_le_4611 (by omega)
  have h_loc_7584 : ∀ j : ℕ, 0 ≤ (T ^ h_le_4317 * T) ^ j := fun j => (pow_pos (mul_pos (h_loc_18580 h_le_4317) adj_101) j).le
  have h_le_6693 : 0 ≤ (T ^ h_le_4317 * T ^ A) ^ cH := (pow_pos (mul_pos (h_loc_18580 h_le_4317) (h_loc_18580 A)) cH).le
  refine ⟨{
      sc := sc, sc₁ := sc₁, g := g, L := L, q₀ := ⟨q, hqp⟩, ℓ := ℓ,
      b := b,
      level_1 := level_1,
      k := k,
      T' := T ^ A,
      n_eq := h_loc_15877, n₁ := h_loc_17953, ω₁ := h_loc_14336.trans h_arg_14006.symm, T₁ := h_loc_24037.trans h_loc_24336.symm,
      e₁ := h_loc_7839.trans h_le_574.symm, τ₁ := h_arg_2089.trans h_arg_8192.symm, G₁ := h_le_5345.trans h_loc_9310.symm,
      lo₁ := h_arg_6609.trans h_arg_5040.symm, Y₁ := h_loc_18984.trans h_arg_8166.symm, exponent_le := h_loc_4755, two_le_level := h_le_7047,
      scale_bounds_1 := by rw [h_arg_8166, h_arg_5040]; linarith,
      scale_bounds := h_loc_2028 c' (by omega) hP1,
      parameter_eq := by rw [h_arg_8166]; exact h_loc_3706,
      ell_le_m := h_ne_zero_152, length_pow_le := h_cont_3,
      scale_eq_4 := by rw [h_mem_1242]; exact h_le_7873,
      logarithmic_bound_2 := by rw [h_mem_1242]; exact h_arg_9554,
      exp_growth_le := by rw [h_lt_389, h_mem_1242, h_loc_8429]; exact h_mem_1482,
      pow_le_scale := by rw [h_loc_24336]; exact h_loc_1774 c' (by omega),
      scale_product_le_pow := by rw [h_arg_8166, h_lt_389, h_loc_24336]; exact h_loc_18334 _ (h_loc_7584 c') (hP1.trans h_le_1094),
      mul_log_base_le := h_le_7836,
      indexed_scale_bounds := fun n _ => by
        rw [h_arg_8166, h_lt_389, h_loc_24336]
        exact ⟨(h_loc_13928 _ (h_loc_7584 c') hP1).trans (h_le_7927 _ _ (by omega)), h_loc_19755.trans (h_le_7927 _ _ (by omega))⟩,
      block_scale_bounds := h_loc_2028 block_matrix_complexity_bound (by omega) hP2,
      modulus_le_two_mul_pow := by rw [h_loc_24336]; exact h_loc_17165,
      filtration_mono := by rw [h_loc_8429]; exact hKL,
      exp_eta_le_discounted_base := by rw [h_mem_1242, h_loc_24336]; exact h_loc_306,
      twenty_le_exponent := by rw [h_lt_389, h_loc_24336]; exact h_loc_16787,
      scaled_size_le_pow := by rw [h_arg_8166, h_lt_389, h_loc_24336]; exact (h_loc_13928 _ (h_loc_7584 block_matrix_complexity_bound) hP2).trans (h_le_7927 _ _ (by omega)),
      scale_pow_le_current_index_1 := by omega,
      mul_log_prime_le_time := by rw [h_loc_24336]; exact h_loc_24330,
      moment_le_pow := by
        rw [h_arg_8166, h_lt_389, h_loc_24336, pow_mul (T ^ h_le_4317 * T) block_matrix_complexity_bound]
        exact h_loc_18334 _ (pow_nonneg (h_loc_7584 block_matrix_complexity_bound) _) (pow_le_pow_left₀ (h_loc_7584 block_matrix_complexity_bound) hP2 _),
      le_three_mul_of_two_le_genus := by
        rw [h_lt_389]; exact (pow_le_pow_left₀ hu0.le h_loc_24987 _).trans (h_le_3913 _ _ (by omega)),
      exceptional_generator_bound := by rw [h_lt_389, h_mem_1242, h_loc_9310]; exact h_loc_1688,
      depth_le := by rw [h_lt_389, h_mem_1242, h_loc_24336]; exact h_loc_13610,
      scale_le_aux := by rw [h_loc_24336]; exact h_mem_380,
      inv_aux_le_error := by rw [h_le_574],
      admissible_aux_scale := h_loc_22458,
      beta_mul_aux_pow_le := by rw [h_lt_389, h_loc_9310]; exact h_loc_4302.trans h_le_5277,
      tau_le_inv_pow := by rw [h_arg_8192]; exact inv_anti₀ (pow_pos (h_loc_18580 A) cH) h_le_2289,
      inv_beta_le_tau := by rw [h_lt_389, h_arg_8192],
      modified_scale_product_le_pow := by rw [h_arg_8166, h_lt_389]; exact h_loc_18334 _ h_le_6693 (h_loc_4302.trans h_le_1094),
      modified_scale_le_pow := by rw [h_arg_8166, h_lt_389]; exact (h_loc_13928 _ h_le_6693 h_loc_4302).trans (h_le_7927 _ _ (by omega)),
      generated_space_le_of_mem := by rw [h_mem_1242, h_loc_24336]; exact h_le_6929,
      log_modulus_le_2 := by rw [h_mem_1242]; exact h_loc_3603,
      eta_le_inv := by rw [h_mem_1242]; exact h_mem_151,
      exponent_mul_log_le := hnb,
      log_scale_le_2 := by rw [h_loc_24336]; exact h_loc_3903,
      two_le_exp_mul_eta := by rw [h_mem_1242]; exact h_le_8677,
      mul_le_scale := by rw [h_loc_24336]; exact h_loc_21059 }, hℓ.le⟩

end com_125
