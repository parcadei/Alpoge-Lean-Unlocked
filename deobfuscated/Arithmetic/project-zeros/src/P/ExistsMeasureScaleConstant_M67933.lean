module
public import P.FiniteMeasureScaleBounds_M03453
public import P.NonnegativeBoundProfile_M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

theorem exists_measure_scale_constant : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, coordinates_of_weight_operator β r < (P : ℕ) ∧ 3 * scale_by_seven_fifths h ≤ ((P : ℕ) : ℝ) * 2 ∧ 2 ≤ h * Real.exp (k₀ * η) ∧
      (∀ μ : ℝ, h * Real.exp (k₀ * η) < μ → μ ≤ 3 * h → μ ∈ ima_100 (P : ℕ)) ∧
      Real.exp (integer_threshold η * η) ≤ 3 ∧ (sc.n : ℝ) * Real.log (P : ℕ) ≤ Θ ∧
      2 * ((Fintype.card (AdmissibleScale Φ β r) : ℝ) + 1) * Real.sqrt (prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) ≤
        prime_power_residue_family_condition.neg_mul_error_bound sc 1 * (3 * scale_by_seven_fifths h * scale_threshold β r) := by
  refine ⟨10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_arg_10194 US zc hN hR P hP
  have hE := hR.env
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have hβ := hN.beta_condition
  have h_le_1161 : 0 < h := hN.h_pos
  have hη := hN.inv_sq_pos
  have h_le_6772 : (20 : ℝ) ≤ Θ := by
    have h1 : (20 : ℝ) ≤ 1 / β := by
      rw [le_div_iff₀ hβ]
      linarith [hN.beta_le_one_twentieth]
    linarith [hR.one_div_beta_le]
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have theta_pow_le_scale_1 : Θ ≤ sc.T := (le_self_pow₀ h_le_5806 (by norm_num : (10 : ℕ) ≠ 0)).trans hE.power_le_tensor_height
  have h_loc_2794 : sc.T ^ 10 ≤ h := hE.cubic_splitting_bound
  have h_loc_14470 : sc.T ≤ h := (le_self_pow₀ pol_110 (by norm_num : (10 : ℕ) ≠ 0)).trans h_loc_2794
  have h_loc_7722 : 1 ≤ h * sc.T := by nlinarith
  have h_le_5352 : h * sc.T ≤ sc.lo := (le_self_pow₀ h_loc_7722 (by norm_num : (10 : ℕ) ≠ 0)).trans hE.lower_scale_ge
  have h_loc_18083 : h * 100 ≤ h * sc.T := mul_le_mul_of_nonneg_left h_loc_22210 h_le_1161.le
  have h_lt_244 : sc.lo ≤ ((P : ℕ) : ℝ) := by
    have := (sc.exists_computable_growth_exponent P hP).1
    exact_mod_cast this
  have h_loc_19448 : ((P : ℕ) : ℝ) ≤ sc.Y := by
    have := (sc.exists_computable_growth_exponent P hP).2
    exact_mod_cast this
  have h_le_3849 : h * 100 ≤ ((P : ℕ) : ℝ) := by linarith
  have hEpos : 0 < Real.exp (k₀ * η) := Real.exp_pos _
  have h_loc_108 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_le_4120 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := h_loc_108.symm
      _ ≤ Real.exp (k₀ * η) * sc.T :=
        mul_le_mul_of_nonneg_left (hR.exp_le_pow_mul_exp.trans theta_pow_le_scale_1) hEpos.le
  have polynomial_relation_iff : sc.T * sc.T ≤ h := by
    have := pow_le_pow_right₀ pol_110 (show 2 ≤ 10 by norm_num)
    nlinarith
  have hei_109 : sc.T ≤ h * Real.exp (k₀ * η) := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * (Real.exp (k₀ * η) * sc.T) := mul_le_mul_of_nonneg_left h_le_4120 h_loc_18580.le
      _ = (sc.T * sc.T) * Real.exp (k₀ * η) := by ring
      _ ≤ h * Real.exp (k₀ * η) := mul_le_mul_of_nonneg_right polynomial_relation_iff hEpos.le
  have h_le_110 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
    have := Real.log_le_log hP0 h_loc_19448
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans hE.log_scale_1
  refine ⟨?_, ?_, by linarith, ?_, ?_, h_le_110, ?_⟩
  · have : ((coordinates_of_weight_operator β r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [hR.weight_coordinate_le_theta]
    exact_mod_cast this
  · unfold scale_by_seven_fifths
    linarith
  · intro μ h1 h2
    rw [w.exists_int_of_linear_tests.1]
    exact ⟨by linarith, by linarith⟩
  · have h_loc_22427 : η ≤ 1 / 2000 := by linarith [hN.scale_eq_4, hN.beta_le_one_twentieth]
    have hk : ((integer_threshold η : ℤ) : ℝ) *  η ≤ Real.log 2 + η := by
      have hc := Int.ceil_lt_add_one   (Real.log 2 / η)
      unfold integer_threshold
      calc ((⌈Real.log 2 / η⌉ : ℤ)     : ℝ) * η ≤ (Real.log 2 / η + 1) * η :=
            mul_le_mul_of_nonneg_right hc.le hη.le
        _ = Real.log 2 + η := by rw    [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp η ≤ 1 + 2  * η := by
      have habs := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at habs
      linarith [le_abs_self (Real.exp  η - 1)]
    calc Real.exp (((integer_threshold η : ℤ) :  ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.2 hk
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 3 := by linarith
  ·
    have hM : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T := by
      have h1 := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 100000 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h1
      exact hR.card_le.trans h1
    have h_loc_13847 : ((coordinates_of_weight_operator β r : ℕ) : ℝ) ≤ sc.T := hR.weight_coordinate_le_theta.trans theta_pow_le_scale_1
    have h_le_8807 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    have h_loc_15549 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := h_le_110.trans theta_pow_le_scale_1
    have hlo_101 : prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n ≤ (2 * sc.T ^ 2) ^ 2 := by
      have e : prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n =
          (((coordinates_of_weight_operator β r : ℕ) : ℝ) + 1) * ((coordinates_of_weight_operator β r : ℕ) : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by
        unfold prime_measure_bound_2
        push_cast
        ring
      have h0 : (0 : ℝ) ≤ ((coordinates_of_weight_operator β r : ℕ) : ℝ) := Nat.cast_nonneg _
      have hA : (((coordinates_of_weight_operator β r : ℕ) : ℝ) + 1) * ((coordinates_of_weight_operator β r : ℕ) : ℝ) ^ 2 ≤ (2 * sc.T) * sc.T ^ 2 := by
        have h3 : ((coordinates_of_weight_operator β r : ℕ) : ℝ) + 1 ≤ 2 * sc.T := by linarith
        have h4 : ((coordinates_of_weight_operator β r : ℕ) : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h0 h_loc_13847 2
        exact mul_le_mul h3 h4 (by positivity) (by linarith)
      rw [e]
      calc _ ≤ (2 * sc.T) * sc.T ^ 2 * sc.T := mul_le_mul hA h_loc_15549 h_le_8807 (by positivity)
        _ = 2 * sc.T ^ 4 := by ring
        _ ≤ 4 * sc.T ^ 4 := by linarith [pow_pos h_loc_18580 4]
        _ = (2 * sc.T ^ 2) ^ 2 := by ring
    have hs : Real.sqrt (prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) ≤ 2 * sc.T ^ 2 := by
      calc Real.sqrt (prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) ≤ Real.sqrt ((2 * sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt hlo_101
        _ = 2 * sc.T ^ 2 := Real.sqrt_sq (by positivity)
    have hM1 : (Fintype.card (AdmissibleScale Φ β r) : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have hLHS : 2 * ((Fintype.card (AdmissibleScale Φ β r) : ℝ) + 1) * Real.sqrt (prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n) ≤
        8 * sc.T ^ 3 := by
      calc 2 * ((Fintype.card (AdmissibleScale Φ β r) : ℝ) + 1) * Real.sqrt (prime_measure_bound_2 (P : ℕ) (coordinates_of_weight_operator β r) sc.n)
          ≤ 2 * (2 * sc.T) * (2 * sc.T ^ 2) :=
            mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)
        _ = 8 * sc.T ^ 3 := by ring
    have h_le_335 : sc.T⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h_le_5827 : (1 : ℝ) ≤ ((scale_threshold β r : ℕ) : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hN.one_le_rank
      unfold scale_threshold
      push_cast
      linarith [(Nat.cast_nonneg (coordinates_of_weight_operator β r) : (0 : ℝ) ≤ _)]
    have abv_100 : (2 : ℝ) ≤ sc.T ^ 6 := by
      have := pow_le_pow_right₀ pol_110 (show 1 ≤ 6 by norm_num)
      rw [pow_one] at this
      linarith
    have h_le_1593 : 2 * sc.T ^ 4 ≤ h := by
      calc 2 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right abv_100 (by positivity)
        _ = sc.T ^ 10 := by ring
        _ ≤ h := h_loc_2794
    have hmid : 8 * sc.T ^ 3 ≤ sc.T⁻¹ * (4 * h) := by
      rw [← div_eq_inv_mul, le_div_iff₀ h_loc_18580]
      nlinarith
    have hA : 4 * h ≤ 3 * scale_by_seven_fifths h * ((scale_threshold β r : ℕ) : ℝ) := by
      have : h * 1 ≤ h * ((scale_threshold β r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h_le_5827 h_le_1161.le
      unfold scale_by_seven_fifths
      nlinarith
    have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      exact Real.rpow_nonneg h_loc_18580.le _
    calc _ ≤ 8 * sc.T ^ 3 := hLHS
      _ ≤ sc.T⁻¹ * (4 * h) := hmid
      _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 * (3 * scale_by_seven_fifths h * ((scale_threshold β r : ℕ) : ℝ)) :=
        mul_le_mul h_le_335 hA (by linarith) h_loc_20242

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4
