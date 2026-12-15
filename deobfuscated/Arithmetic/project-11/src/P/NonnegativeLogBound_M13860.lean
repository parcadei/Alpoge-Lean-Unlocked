import P.ArithmeticComplexityBounds_M32193

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

private lemma bin_entropy_le_log_inv {q : ℝ} (tangent_size_one_of_height_axioms : q < 1) :
    Real.binEntropy q ≤ q * (Real.log q⁻¹ + 1) := by
  have h_ne_zero_835 : 0 < 1 - q := sub_pos.2 tangent_size_one_of_height_axioms
  have h : (1 - q) * Real.log (1 - q)⁻¹ ≤ q :=
    calc (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h_ne_zero_835)) h_ne_zero_835.le
      _ = q := by rw [mul_sub, mul_inv_cancel₀ h_ne_zero_835.ne']; ring
  rw [Real.binEntropy]
  linarith

def nonnegative_log_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n)
  (b C : ℕ) (J t : ℝ), PrimeWindowBounds S b J t → PrimeSumParameters_2 n b C S.combined_degree_bound_4 J t →
  S.residue_scale ≤ 5 * J ^ 5 ∧ S.residue_constant_2 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.scaled_sqrt_binary_entropy_with_log_term p ≤ S.lam / t ^ 6

theorem nonnegative_log_bound : nonnegative_log_condition_1 := by
  intro A d n S b C J t hS hL
  have blo_104 : (20 : ℝ) ≤ J := hL.twenty_le_index
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have ht : (20 : ℝ) ≤ t := by linarith [hL.parameter_bounds_1.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have h_le_3719 : t ^ 500 ≤ J := by
    have hb := hL.twenty_le_base
    exact (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)).trans hL.scale_pow_le_3
  have height_pair_one : t ^ 2 ≤ J := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)).trans h_le_3719
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have h_le_8654 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021]; norm_num
  have h_loc_12488 : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021]; norm_num
  have h_loc_5747 : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021, ← Real.rpow_neg h_loc_16021]; norm_num
  have h_loc_275 : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021, ← Real.rpow_neg h_loc_16021]; norm_num
  have hR : (S.unimodular_lift_bound_2 : ℝ) ≤ w ^ 6 := by
    rw [hS.unimodular_lift_bound_2, ← h_loc_12488]; exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have h_le_389 : (S.unimodular_lift_bound_2 : ℝ) ^ 2 ≤ J :=
      calc (S.unimodular_lift_bound_2 : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := by gcongr
        _ ≤ w ^ 24 := by rw [← pow_mul]; exact pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := h_le_8654
    have hc : S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2 ≤ J ^ 2 :=
      calc S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2 ≤ t ^ 2 * (S.unimodular_lift_bound_2 : ℝ) ^ 2 := by
            gcongr; exact hS.combined_degree_bound_4
        _ ≤ J * J := by gcongr
        _ = J ^ 2 := by ring
    rw [PrimeCutoffData.residue_scale, hS.height_error_term, hS.η, inv_pow, div_inv_eq_mul]
    calc 4 * (J ^ 3 + S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2) * J ^ 2
        ≤ 4 * (J ^ 3 + J ^ 2) * J ^ 2 := by gcongr
      _ ≤ 5 * J ^ 5 := by linarith [mul_nonneg (pow_nonneg h_loc_16021 4) (by linarith : (0 : ℝ) ≤ J - 4)]
  ·
    rw [PrimeCutoffData.residue_constant_2, hS.η, h_loc_5747, ← h_le_8654]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.unimodular_lift_bound_2 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [h_loc_275] at hp
    have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
          _ ≤ t ^ 4 * t ^ 42 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 46 := by ring
          _ ≤ J := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)).trans h_le_3719
          _ = (w ^ 8) ^ 3 := by rw [← h_le_8654]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have h_loc_14296 : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 14) mem_base_of_mem_dvr_localizations]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have tan_101 : 0 < q := by positivity
    have rat_norm_inv_two_le_one : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have h_le_6852 : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← h_le_8654]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans rat_norm_inv_two_le_one⟩ ⟨tan_101.le, rat_norm_inv_two_le_one⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := bin_entropy_le_log_inv (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) h_le_6852).trans hL.derivation_bound_of_gauss_valuation
    have hsum : Real.binEntropy p + p * (n * S.log_scale) ≤ (1 / (4 * t ^ 6)) ^ 2 := by
      rw [hS.log_scale]
      have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := by gcongr
      have height_comparison_of_auxiliary_hypotheses : t + 1 + n * (11 * t) ≤ t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hL.parameter_bounds_1.2.1 (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left height_comparison_of_auxiliary_hypotheses tan_101.le]
    rw [PrimeCutoffData.scaled_sqrt_binary_entropy_with_log_term]
    calc 4 * (S.lam : ℝ) * √(Real.binEntropy p + p * (n * S.log_scale))
        ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

end ExplicitBounds_1
