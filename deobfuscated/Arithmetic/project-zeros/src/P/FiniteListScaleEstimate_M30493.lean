module
public import P.UltrascaleGrowthBounds_M20042

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteEntropy_1 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1


theorem scale_parameter_estimate (extension_set_of_finset : ℕ) (c c₁ Θ T h η M N len ϖ o k t : ℝ)
    (hc₁ : (4 * extension_set_of_finset + 20 : ℝ) ≤ c₁) (hc : (1000000 : ℝ) * extension_set_of_finset + 1000000 * c₁ + 1000000 ≤ c)
    (hΘ : 10 ^ 9 ≤ Θ) (hT : 10 ^ 5000 ≤ T) (h_loc_18456 : Θ ^ c ≤ T) (theta_pow_le_scale_1 : Θ ≤ T) (h_loc_2794 : T ≤ h)
    (h_le_8576 : T ^ 30 ≤ h) (hlt_103 : 0 < η) (hη : η ≤ Θ ^ (-c)) (h_le_1001 : 0 ≤ o) (ho : o ≤ Θ ^ (-(c / 243)))
    (hM : 2 ≤ M) (lie_103 : 0 ≤ N) (hN : N ≤ 2 * Θ) (hlo_200 : 0 ≤ len) (hl : len ≤ N)
    (matrix_comparison_of_local_data : 0 ≤ k) (hk : k ≤ 2 * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20)) (h_ne_zero_1094 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-(c / 10)))
    (exc_101 : 0 ≤ t) (ht : t ≤ 2 * h / Θ ^ (4 * extension_set_of_finset + 10))
    (B : ℝ) (hB : B = 2 * h * Θ ^ 10 * (Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + t +
      Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) + (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)))
    (X : ℝ) (h_mem_1673 : X = (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) :
    0 ≤ M * (Θ ^ 4) ^ extension_set_of_finset * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) ∧
    N * (M * (Θ ^ 4) ^ extension_set_of_finset * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X ≤
      h * M / (100 * Θ) ∧
    N * ((Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o) + len * o ≤ Θ ^ (-c₁) / 100 ∧
    o ≤ Θ ^ (-c₁) / 100 := by
  have h_le_3767 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have h_ne_zero_651 : Θ ≠ 0 := h_le_3767.ne'
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_le_4227 : (10000 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_loc_595 : (360000 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (360000 : ℝ) ≤ 10 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have log_height_linear_family : 0 < h := lt_of_lt_of_le adj_101 h_loc_2794
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans pol_110 h_loc_2794
  have extension_size_le : (0 : ℝ) ≤ extension_set_of_finset := Nat.cast_nonneg _
  have first_period_eq : 0 ≤ M := by linarith
  have h_loc_20910 : ∀ n : ℕ, Θ ^ n = Θ ^ (n : ℝ) := fun n => (Real.rpow_natCast Θ n).symm
  have mono : ∀ a b : ℝ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => Real.rpow_le_rpow_of_exponent_le h_le_5806 hab
  have hA : (Θ ^ 4) ^ extension_set_of_finset = Θ ^ (4 * (extension_set_of_finset : ℝ)) := by
    rw [← pow_mul, h_loc_20910, Nat.cast_mul, Nat.cast_ofNat]
  have h_ne_zero_861 : 0 ≤ (Θ ^ 4) ^ extension_set_of_finset := by positivity
  have hP : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 = Θ ^ (4 * (extension_set_of_finset : ℝ) + 10) := by
    rw [hA, h_loc_20910 10, ← Real.rpow_add h_le_3767]; norm_num
  have hu : Θ ^ (-10 : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg h_le_3767.le, h_loc_20910 10]; norm_num
  have hu0 : 0 ≤ Θ ^ (-10 : ℝ) := Real.rpow_nonneg h_le_3767.le _
  have norm_root_le_coeff_sum : ∀ s y r : ℝ, 0 ≤ s → s ≤ Θ ^ y → 0 ≤ r → s ^ r ≤ Θ ^ (y * r) := by
    intro s y r hs hsy hr
    rw [Real.rpow_mul h_le_3767.le]
    exact Real.rpow_le_rpow hs hsy hr
  have h_loc_1407 : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → Real.sqrt s ≤ Θ ^ (y * (1 / 2)) := by
    intro s y hs hsy
    rw [Real.sqrt_eq_rpow]
    exact norm_root_le_coeff_sum s y _ hs hsy (by norm_num)
  have small : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * extension_set_of_finset + 20) →
      Θ ^ (4 * (extension_set_of_finset : ℝ) + 10) * s ≤ Θ ^ (-10 : ℝ) := by
    intro s y hs hsy hy
    calc Θ ^ (4 * (extension_set_of_finset : ℝ) + 10) * s ≤ Θ ^ (4 * (extension_set_of_finset : ℝ) + 10) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg h_le_3767.le _)
      _ = Θ ^ (4 * (extension_set_of_finset : ℝ) + 10 + y) := (Real.rpow_add h_le_3767 _ _).symm
      _ ≤ Θ ^ (-10 : ℝ) := mono _ _ (by linarith)
  have ae_smul_norm_le_of_kernel_ne_zero : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * extension_set_of_finset + c₁ + 10) →
      (Θ ^ 4) ^ extension_set_of_finset * s ≤ Θ ^ (-c₁ - 10) := by
    intro s y hs hsy hy
    rw [hA]
    calc Θ ^ (4 * (extension_set_of_finset : ℝ)) * s ≤ Θ ^ (4 * (extension_set_of_finset : ℝ)) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg h_le_3767.le _)
      _ = Θ ^ (4 * (extension_set_of_finset : ℝ) + y) := (Real.rpow_add h_le_3767 _ _).symm
      _ ≤ Θ ^ (-c₁ - 10) := mono _ _ (by linarith)
  have h_loc_21426 := h_loc_1407 ϖ _ h_ne_zero_1094 hϖ
  have h_lt_554 := norm_root_le_coeff_sum η (-c) (1 / 4) hlt_103.le hη (by norm_num)
  have hso := h_loc_1407 o _ h_le_1001 ho
  have hTs : T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-(c / 300)) := by
    have h1 : Θ ^ (c / 300) ≤ T ^ (1 / 300 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg h_le_3767.le c) h_loc_18456 (by norm_num : (0 : ℝ) ≤ 1 / 300)
      rwa [← Real.rpow_mul h_le_3767.le, mul_one_div] at this
    rw [Real.rpow_neg adj_101.le, Real.rpow_neg h_le_3767.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h_le_3767 _) h1
  have h_le_2925 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have evr_100 : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * Θ ^ (-c₁) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg h_le_3767.le _) le_rfl (by linarith)
  have blm_100 : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * Real.sqrt ϖ ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) h_loc_21426 (by linarith only [hc, hc₁, extension_size_le])
  have def_100 : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * η ^ (1 / 4 : ℝ) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg hlt_103.le _) h_lt_554 (by linarith only [hc, hc₁, extension_size_le])
  have par_102 : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * Real.sqrt o ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) hso (by linarith)
  have ideal_polynomial_data : (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ h_le_2925 hTs (by linarith)
  have h_loc_21089 : (Θ ^ 4) ^ extension_set_of_finset * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h_le_2925) ideal_polynomial_data
    exact le_mul_of_one_le_right h_ne_zero_861 (one_le_pow₀ h_le_5806)
  have auxiliary_height_bound : (Θ ^ 4) ^ extension_set_of_finset * t ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have e : Θ ^ (4 * extension_set_of_finset + 10) = (Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 := by ring
    have h_ne_zero_421 : (Θ ^ 4) ^ extension_set_of_finset ≠ 0 := pow_ne_zero _ (pow_ne_zero _ h_ne_zero_651)
    calc (Θ ^ 4) ^ extension_set_of_finset * t ≤ (Θ ^ 4) ^ extension_set_of_finset * (2 * h / Θ ^ (4 * extension_set_of_finset + 10)) :=
          mul_le_mul_of_nonneg_left ht h_ne_zero_861
      _ = 2 * h * Θ ^ (-10 : ℝ) := by
          rw [e, hu]; field_simp
  have hQ : ((Θ ^ 4) ^ extension_set_of_finset) ^ 3 * Θ ^ 30 = Θ ^ (12 * (extension_set_of_finset : ℝ) + 30) := by
    rw [show ((Θ ^ 4) ^ extension_set_of_finset) ^ 3 * Θ ^ 30 = Θ ^ (12 * extension_set_of_finset + 30) by ring, h_loc_20910]; norm_num
  have h_loc_16678 : Θ ^ (12 * (extension_set_of_finset : ℝ) + 30) * ϖ ≤ Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ) := by
    rw [← Real.rpow_add h_le_3767]
    calc Θ ^ (12 * (extension_set_of_finset : ℝ) + 30) * ϖ ≤ Θ ^ (12 * (extension_set_of_finset : ℝ) + 30) * Θ ^ (-(c / 10)) :=
          mul_le_mul_of_nonneg_left hϖ (Real.rpow_nonneg h_le_3767.le _)
      _ = Θ ^ (12 * (extension_set_of_finset : ℝ) + 30 + -(c / 10)) := (Real.rpow_add h_le_3767 _ _).symm
      _ ≤ Θ ^ (-10 + -10 : ℝ) := mono _ _ (by linarith)
  have polynomial_matrix_data_1 : (Θ ^ 4) ^ extension_set_of_finset * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have h2u : 0 ≤ 2 * h * Θ ^ (-10 : ℝ) := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) log_height_linear_family.le) hu0
    have key : ((Θ ^ 4) ^ extension_set_of_finset) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by
      have e1 : ((Θ ^ 4) ^ extension_set_of_finset) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) =
          2 * h ^ 2 * (((Θ ^ 4) ^ extension_set_of_finset) ^ 2 * Θ ^ 10 * k) * ϖ := by ring
      have e2 : ((Θ ^ 4) ^ extension_set_of_finset) ^ 2 * Θ ^ 10 * k ≤ 2 * Θ ^ (12 * (extension_set_of_finset : ℝ) + 30) := by
        rw [← hQ]
        calc ((Θ ^ 4) ^ extension_set_of_finset) ^ 2 * Θ ^ 10 * k
            ≤ ((Θ ^ 4) ^ extension_set_of_finset) ^ 2 * Θ ^ 10 * (2 * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 20)) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 2 * (((Θ ^ 4) ^ extension_set_of_finset) ^ 3 * Θ ^ 30) := by ring
      rw [e1]
      calc 2 * h ^ 2 * (((Θ ^ 4) ^ extension_set_of_finset) ^ 2 * Θ ^ 10 * k) * ϖ
          ≤ 2 * h ^ 2 * (2 * Θ ^ (12 * (extension_set_of_finset : ℝ) + 30)) * ϖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) h_ne_zero_1094
        _ = 4 * h ^ 2 * (Θ ^ (12 * (extension_set_of_finset : ℝ) + 30) * ϖ) := by ring
        _ ≤ 4 * h ^ 2 * (Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ)) := mul_le_mul_of_nonneg_left h_loc_16678 (by positivity)
        _ = (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by ring
    calc (Θ ^ 4) ^ extension_set_of_finset * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ)
        = Real.sqrt (((Θ ^ 4) ^ extension_set_of_finset) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_ne_zero_861]
      _ ≤ Real.sqrt ((2 * h * Θ ^ (-10 : ℝ)) ^ 2) := Real.sqrt_le_sqrt key
      _ = 2 * h * Θ ^ (-10 : ℝ) := Real.sqrt_sq h2u
  have hAB : (Θ ^ 4) ^ extension_set_of_finset * B ≤ 14 * (h * Θ ^ (-10 : ℝ)) := by
    have e : (Θ ^ 4) ^ extension_set_of_finset * B = h / 2 * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * Θ ^ (-c₁)) +
        2 * h * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * Real.sqrt ϖ) + 2 * h * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * η ^ (1 / 4 : ℝ)) +
        2 * h * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * Real.sqrt o) + (Θ ^ 4) ^ extension_set_of_finset * t +
        (Θ ^ 4) ^ extension_set_of_finset * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) +
        2 * h * ((Θ ^ 4) ^ extension_set_of_finset * Θ ^ 10 * T ^ (-(1 / 300 : ℝ))) + h * ((Θ ^ 4) ^ extension_set_of_finset * T ^ (-(1 / 300 : ℝ))) := by
      rw [hB]; ring
    rw [e]
    have t1 := mul_le_mul_of_nonneg_left evr_100 log_height_linear_family.le
    have t2 := mul_le_mul_of_nonneg_left blm_100 log_height_linear_family.le
    have matrix_submodule_bound_combined := mul_le_mul_of_nonneg_left def_100 log_height_linear_family.le
    have integral_base_of_positive_level := mul_le_mul_of_nonneg_left par_102 log_height_linear_family.le
    have prime_condition_of_torsion_uniformization := mul_le_mul_of_nonneg_left ideal_polynomial_data log_height_linear_family.le
    have t8 := mul_le_mul_of_nonneg_left h_loc_21089 log_height_linear_family.le
    have t9 : 0 ≤ h * Θ ^ (-10 : ℝ) := mul_nonneg log_height_linear_family.le hu0
    linear_combination (1 / 2 : ℝ) * t1 + 2 * t2 + 2 * matrix_submodule_bound_combined + 2 * integral_base_of_positive_level + auxiliary_height_bound + polynomial_matrix_data_1 + 2 * prime_condition_of_torsion_uniformization + t8 + (1 / 2 : ℝ) * t9
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt log_height_linear_family.le
  have h_ne_zero_710 : 0 < Real.sqrt h := Real.sqrt_pos.mpr log_height_linear_family
  have h_loc_14488 : Real.log h ≤ 2 * Real.sqrt h := by
    have e := Real.log_sqrt log_height_linear_family.le
    have := Real.log_le_sub_one_of_pos h_ne_zero_710
    linarith
  have h_le_3053 : Real.log ((h * T) ^ 3) ≤ 12 * Real.sqrt h := by
    rw [Real.log_pow]
    have h1 : Real.log (h * T) ≤ Real.log (h * h) :=
      Real.log_le_log (mul_pos log_height_linear_family adj_101) (mul_le_mul_of_nonneg_left h_loc_2794 log_height_linear_family.le)
    rw [Real.log_mul log_height_linear_family.ne' log_height_linear_family.ne'] at h1
    push_cast
    linarith
  have hle_124 : 0 ≤ Real.log ((h * T) ^ 3) :=
    Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_3732 pol_110))
  have h_loc_7889 : T ^ 15 ≤ Real.sqrt h := by
    calc T ^ 15 = Real.sqrt ((T ^ 15) ^ 2) := (Real.sqrt_sq (pow_nonneg adj_101.le 15)).symm
      _ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by
          have e : (T ^ 15) ^ 2 = T ^ 30 := by ring
          rw [e]; exact h_le_8576)
  have hX : X ≤ h / (10000 * Θ ^ 2) / 3 := by
    rw [h_mem_1673, div_div, le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos h_le_3767 2)) (by norm_num))]
    have h_le_1350 : Θ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ h_le_3767.le theta_pow_le_scale_1 2
    have h_le_1936 : 0 ≤ (T ^ 2) ^ 6 := by positivity
    calc (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) * (10000 * Θ ^ 2 * 3)
        ≤ (T ^ 2) ^ 6 * (12 * Real.sqrt h) * (10000 * T ^ 2 * 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_le_3053 h_le_1936) (by linarith only [h_le_1350]) (by positivity) (by positivity)
      _ = 360000 * T ^ 14 * Real.sqrt h := by ring
      _ ≤ T * T ^ 14 * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_595 (pow_nonneg adj_101.le _)) h_ne_zero_710.le
      _ = T ^ 15 * Real.sqrt h := by ring
      _ ≤ Real.sqrt h * Real.sqrt h := mul_le_mul_of_nonneg_right h_loc_7889 h_ne_zero_710.le
      _ = h := hsq
  have h_loc_24386 : 0 ≤ X := by rw [h_mem_1673]; exact mul_nonneg (by positivity) hle_124
  have wed_100 : Θ ^ (-10 : ℝ) ≤ 1 / (10000 * Θ ^ 2) := by
    rw [hu, one_div]
    apply inv_anti₀ (mul_pos (by norm_num) (pow_pos h_le_3767 2))
    have h_loc_9582 : Θ ≤ Θ ^ 8 := le_self_pow₀ h_le_5806 (by norm_num)
    calc 10000 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [h_le_4227, h_loc_9582]) (by positivity)
      _ = Θ ^ 10 := by ring
  have h_ne_zero_699 : 0 ≤ h / (10000 * Θ ^ 2) := by positivity
  have h_le_8456 : (Θ ^ 4) ^ extension_set_of_finset * B ≤ 14 * (h / (10000 * Θ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left wed_100 log_height_linear_family.le
    rw [mul_one_div] at this
    linarith only [this, hAB]
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h2 : 0 ≤ 2 * h * Θ ^ 10 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) log_height_linear_family.le) (by positivity)
    have s1 : 0 ≤ Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o :=
      add_nonneg (add_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg h_le_3767.le _) (by norm_num))
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg hlt_103.le _)) (Real.sqrt_nonneg _)
    have s2 := Real.sqrt_nonneg (k * (2 * h * Θ ^ 10) * h * ϖ)
    have h_le_3643 : 0 ≤ 2 * h * Θ ^ 10 + h := add_nonneg h2 log_height_linear_family.le
    have mul_vec_eq_zero_of_det_ne_zero : 0 ≤ (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)) := mul_nonneg h_le_3643 h_le_2925
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h2 s1) exc_101) s2) mul_vec_eq_zero_of_det_ne_zero
  have hD0 : 0 ≤ M * (Θ ^ 4) ^ extension_set_of_finset * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) :=
    add_nonneg (mul_nonneg (mul_nonneg first_period_eq h_ne_zero_861) hB0) (mul_nonneg (by positivity) hle_124)
  have hw0 : 0 ≤ Θ ^ (-c₁ - 10) := Real.rpow_nonneg h_le_3767.le _
  have g1 := ae_smul_norm_le_of_kernel_ne_zero _ _ (Real.sqrt_nonneg _) h_loc_21426 (by linarith)
  have g2 := ae_smul_norm_le_of_kernel_ne_zero _ _ (Real.rpow_nonneg hlt_103.le _) h_lt_554 (by linarith)
  have lift_compatibility_of_intertwining := ae_smul_norm_le_of_kernel_ne_zero _ _ (Real.sqrt_nonneg _) hso (by linarith only [hc, hc₁, extension_size_le])
  have level_subgroup_of_matrix_and_polynomial : o ≤ Θ ^ (-c₁ - 10) := le_trans ho (mono _ _ (by linarith only [hc, hc₁, extension_size_le]))
  have h_le_4032 : Θ ^ (-c₁) = Θ ^ (-c₁ - 10) * Θ ^ 10 := by
    rw [h_loc_20910 10, ← Real.rpow_add h_le_3767]; congr 1; push_cast; ring
  have h_le_2819 : 1600 * Θ ≤ Θ ^ 10 := by
    calc 1600 * Θ ≤ Θ ^ 9 * Θ :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith only [h_le_4227]) (le_self_pow₀ h_le_5806 (by norm_num))) h_le_3767.le
      _ = Θ ^ 10 := by ring
  have h_le_6005 : 1600 * (Θ * Θ ^ (-c₁ - 10)) ≤ Θ ^ 10 * Θ ^ (-c₁ - 10) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_2819 hw0
  have hw1 : Θ ^ (-c₁ - 10) ≤ Θ * Θ ^ (-c₁ - 10) := le_mul_of_one_le_left hw0 h_le_5806
  refine ⟨hD0, ?_, ?_, ?_⟩
  · have hR : h * M / (100 * Θ) = 100 * (Θ * M * (h / (10000 * Θ ^ 2))) := by
      field_simp <;> ring
    rw [hR]
    have t1 : N * (M * ((Θ ^ 4) ^ extension_set_of_finset * B)) ≤ 2 * Θ * (M * (14 * (h / (10000 * Θ ^ 2)))) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left h_le_8456 first_period_eq) (mul_nonneg first_period_eq (mul_nonneg h_ne_zero_861 hB0)) (mul_nonneg (by norm_num) h_le_3767.le)
    have t2 : (200 * N + len + 2) * X ≤ 403 * Θ * (h / (10000 * Θ ^ 2) / 3) :=
      mul_le_mul (by linarith only [hN, hl, h_le_4227]) hX h_loc_24386 (mul_nonneg (by norm_num) h_le_3767.le)
    have matrix_submodule_bound_combined : 2 * (Θ * (h / (10000 * Θ ^ 2))) ≤ Θ * M * (h / (10000 * Θ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg h_le_3767.le h_ne_zero_699)
      linarith only [this]
    have e : N * (M * (Θ ^ 4) ^ extension_set_of_finset * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X =
        N * (M * ((Θ ^ 4) ^ extension_set_of_finset * B)) + (200 * N + len + 2) * X := by
      rw [h_mem_1673]; ring
    rw [e]
    have integral_base_of_positive_level := mul_nonneg h_le_3767.le h_ne_zero_699
    linarith only [t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level]
  · rw [h_le_4032]
    have hI0 : 0 ≤ (Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o :=
      add_nonneg (mul_nonneg h_ne_zero_861 (by positivity)) (by linarith only [h_le_1001])
    have hI : (Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o ≤ 7 * Θ ^ (-c₁ - 10) := by
      have e : (Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) =
          (Θ ^ 4) ^ extension_set_of_finset * Real.sqrt ϖ + (Θ ^ 4) ^ extension_set_of_finset * η ^ (1 / 4 : ℝ) + (Θ ^ 4) ^ extension_set_of_finset * Real.sqrt o := by ring
      rw [e]; linarith only [g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial]
    have t1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    have t2 := mul_le_mul (le_trans hl hN) level_subgroup_of_matrix_and_polynomial h_le_1001 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    linarith only [t1, t2, h_le_6005]
  · rw [h_le_4032]; linarith only [level_subgroup_of_matrix_and_polynomial, hw1, h_le_6005, hw0]

theorem finite_list_scale_estimate (extension_set_of_finset : ℕ) (c₁ : ℝ) (hc₁ : (4 * extension_set_of_finset + 20 : ℝ) ≤ c₁) (c : ℕ) (hc : 10 ^ 6 * (extension_set_of_finset + ⌈c₁⌉₊ + 1) ≤ c)
    {Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {e e' : ℕ → ℕ} {G : ℕ} {L : List ℕ}
    (F : UltrascaleGrowthBounds extension_set_of_finset c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    0 ≤ ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ) (Θ ^ (-c₁) / 4)
      (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    (L.sum : ℝ) * ultrascale_error_1 extension_set_of_finset sc h η (Fintype.card (Λ × Fin (m + 1))) (bounded_analytic_chart_of_prime extension_set_of_finset Θ) (Θ ^ 4) (window_scale h Θ) (Θ ^ (-c₁) / 4)
      (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      ((L.length : ℝ) + 2) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤
      h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ∧
    (L.sum : ℝ) * ((Θ ^ 4) ^ extension_set_of_finset * (Real.sqrt (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) +
      4 * o₁ sc) + L.length * o₁ sc ≤ Θ ^ (-c₁) / 100 ∧
    o₁ sc ≤ Θ ^ (-c₁) / 100 := by
  have hcR : (1000000 : ℝ) * extension_set_of_finset + 1000000 * c₁ + 1000000 ≤ c := by
    have h1 : ((10 ^ 6 * (extension_set_of_finset + ⌈c₁⌉₊ + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at h1
    have h2 := Nat.le_ceil c₁
    norm_num at h1
    linarith
  have h_loc_2626 : 30 ≤ c := by
    have h := hc
    norm_num at h
    omega
  have adj_101 : 0 ≤ sc.T := le_trans (by positivity) F.hundred_le_thirtieth_power
  have h_le_1001 : 0 ≤ o₁ sc := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_nonneg adj_101 _
  have h_loc_18456 : Θ ^ (c : ℝ) ≤ sc.T := by
    rw [Real.rpow_natCast]; exact F.theta_pow_le_scale c le_rfl
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by simpa using F.theta_pow_le_scale 1 (by omega)
  have h_loc_2794 : sc.T ≤ h := by simpa using F.T_pow 1 (by omega)
  unfold ultrascale_error_1 window_scale
  exact scale_parameter_estimate extension_set_of_finset (c : ℝ) c₁ Θ sc.T h η (Fintype.card (Λ × Fin (m + 1)) : ℝ) (L.sum : ℝ)
    (L.length : ℝ) (scale_function (ultrascale_bound_1 sc G (bounded_analytic_chart_of_prime extension_set_of_finset Θ))) (o₁ sc) (bounded_analytic_chart_of_prime extension_set_of_finset Θ : ℝ) (differential_dependence_of_paired_bounds extension_set_of_finset h Θ : ℝ) hc₁ hcR F.hundred_le_theta F.hundred_le_thirtieth_power
    h_loc_18456 theta_pow_le_scale_1 h_loc_2794 (F.T_pow 30 h_loc_2626) F.inv_sq_pos F.scale_eq_4 h_le_1001 F.error_le_theta_rpow F.two_le_size (Nat.cast_nonneg _) F.period_index_le_exp
    (Nat.cast_nonneg _) F.exponential_scale_bound (Nat.cast_nonneg _) F.jet_submodule_le F.varpi_nonneg F.log_measure_le_rpow (NNReal.coe_nonneg _)
    F.le_of_maximal_lie_bound _ rfl _ rfl

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
