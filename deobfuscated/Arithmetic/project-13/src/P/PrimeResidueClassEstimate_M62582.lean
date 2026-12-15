import P.MemSupMultiplesIff_M70776

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.FlatUltrafilterModel

theorem prime_residue_class_estimate : modular_approximation_condition := by
  intro A d n S b C J t hN hB
  have h_loc_22886 := hB.scale_power_mul_succ_le
  have h_loc_16021 : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have h_loc_7132 : (0:ℝ) < J := by linarith
  obtain ⟨_, height_comparison_of_auxiliary_hypotheses, _⟩ := hB.two_le_order
  have form_nonneg_of_mem : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h_loc_14708 : (20:ℝ) ≤ t := by linarith
  have mem_base_of_mem_dvr_localizations : (1:ℝ) ≤ t := by linarith
  have exc_101 : (0:ℝ) < t := by linarith
  have h_le_1120 : t ^ 500 ≤ J := by
    have hb := hB.twenty_le_exponent
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
      _ ≤ J := hB.parameter_pow_le
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos h_loc_7132 _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have h_le_8654 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021]; norm_num
  have h_le_5332 : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021]; norm_num
  have h_loc_12990 : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021, ← Real.rpow_neg h_loc_16021]; norm_num
  have h_loc_14296 : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021, ← Real.rpow_neg h_loc_16021]; norm_num
  have h_le_8075 : (S.ThetaAdditionLaw : ℝ) ≤ w ^ 6 := by
    rw [hN.ThetaAdditionLaw, ← h_le_5332]; exact Nat.floor_le (Real.rpow_nonneg h_loc_16021 _)
  have height_pair_one : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)) h_le_1120
  have h_le_2407 : S.prime_density_constant ≤ 5 * J ^ 5 := by
    have h_le_389 : (S.ThetaAdditionLaw : ℝ) ^ 2 ≤ J := by
      calc (S.ThetaAdditionLaw : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_le_8075 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := h_le_8654
    have hX : S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2 ≤ t ^ 2 * (S.ThetaAdditionLaw : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul height_pair_one h_le_389 (by positivity) h_loc_16021
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have h_loc_4412 : J ≠ 0 := h_loc_7132.ne'
    show 4 * (S.auxiliary_matrix_minor + S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.auxiliary_matrix_minor, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have trace_bound_of_entry_bounds : S.trdeg_of_independent_coordinate_polynomials ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [h_loc_12990]
    show Real.sqrt (8 * S.ThetaAdditionLaw * S.η) ≤ _
    rw [hN.η, ← h_le_8654]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h_loc_7145 : w ≠ 0 := hw0.ne'
    calc 8 * (S.ThetaAdditionLaw : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨h_le_2407, trace_bound_of_entry_bounds, ?_⟩
  intro p hp0 hp
  rw [h_loc_14296] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have analytic_estimate_of_local_bounds : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) h_loc_14708 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at analytic_estimate_of_local_bounds; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
        _ ≤ J := h_le_1120
        _ = w ^ 24 := h_le_8654.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have h_lt_939 : 0 < w ^ 8 := by positivity
  have h_loc_21588 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have h_loc_22477 : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have h_mem_1226 : 0 < q := by positivity
  have h_le_5591 : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have tangent_size_one_of_height_axioms : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp h_le_5591⟩ ⟨h_mem_1226.le, h_le_5591⟩ hp
  have h_le_2500 : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have h_loc_19775 : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← h_le_8654]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr h_mem_1226) h_loc_19775
        _ ≤ t := hB.derivation_bound_of_gauss_valuation
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos tangent_size_one_of_height_axioms
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 tangent_size_one_of_height_axioms.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ tangent_size_one_of_height_axioms.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA h_mem_1226.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.residue_polynomial_1) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.residue_polynomial_1]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    have h_loc_16547 : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left height_comparison_of_auxiliary_hypotheses exc_101.le
    have hlo_102 : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left hlo_102 h_mem_1226.le
    have rat_norm_inv_two_le_one : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [rat_norm_inv_two_le_one]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.residue_polynomial_1)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ h_lt_939 (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.residue_polynomial_1)) ≤ S.lam / t ^ 6
  have homogeneous_pred : (0:ℝ) ≤ S.lam := S.lam.2
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.residue_polynomial_1))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring

end w_arith.E.FlatUltrafilterModel
