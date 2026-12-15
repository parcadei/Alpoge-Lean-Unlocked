module

public import P.DistLeOfRareResidueError_M48730
import P.TangentMinorCrossIdentity_M83340

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws

abbrev scale_index_1 (b : ℕ) (J : ℝ) : ℕ := ⌈Real.log J ^ b⌉₊

theorem eventually_log_pow_le_rpow_1 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  have key := (isLittleO_log_rpow_rpow_atTop k hs).bound one_pos
  filter_upwards [key, eventually_ge_atTop 0] with J blo_104 h_loc_16021
  simp only [Real.rpow_natCast, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h_loc_16021 s)] at blo_104
  exact (le_abs_self _).trans blo_104

theorem tendsto_log_pow_div_at_top (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero

theorem tendsto_inv_log_at_top : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

theorem weight_pairing_tendsto_zero : Tendsto weight_pairing_of_twisted_conjugacy atTop (𝓝 0) := by
  have h2 := tendsto_inv_log_at_top.pow 2
  rw [zero_pow two_ne_zero] at h2
  exact h2

variable {b : ℕ} {J : ℝ}

theorem tendsto_log_prime_ratio_zero (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop

theorem pow_le_majorant : Real.log J ^ b ≤ scale_index_1 b J := Nat.le_ceil (Real.log J ^ b)

theorem one_le_scale_index (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ scale_index_1 b J :=
  le_trans (one_le_pow₀ (by linarith)) pow_le_majorant

theorem scale_index_le_log_pow (h : 3 ≤ Real.log J) : scale_index_1 b J ≤ Real.log J ^ (b + 1) := by
  have h1 : (1 : ℝ) ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have h2 : (scale_index_1 b J : ℝ) < Real.log J ^ b + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : Real.log J ^ b + 1 ≤ Real.log J ^ b * Real.log J := by nlinarith
  rw [pow_succ]
  linarith

theorem tendsto_div_scale_index_pow (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * weight_pairing_of_twisted_conjugacy J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (scale_index_1 b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have hpos : ∀ᶠ J in atTop, 0 < Real.log J ^ b := (tendsto_log_prime_ratio_zero hb).eventually_gt_atTop 0
  have hL : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h3 : Tendsto (fun J => 3 * weight_pairing_of_twisted_conjugacy J) atTop (𝓝 0) := by simpa using weight_pairing_tendsto_zero.const_mul 3
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
    filter_upwards [h, hpos] with J blo_104 h_loc_16021
    have hm : 0 < (Real.log J ^ b) ^ m := pow_pos h_loc_16021 m
    rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm _ κ]
    exact blo_104
  have hr : Tendsto (fun J => ((scale_index_1 b J : ℝ) / Real.log J ^ b) ^ m) atTop (𝓝 1) := by
    simpa using (tendsto_nat_ceil_div_atTop.comp (tendsto_log_prime_ratio_zero hb)).pow m
  have hq := hL.div hr one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hpos] with J h_loc_16021
  simp only [Pi.div_apply]
  rw [div_pow, div_div_div_cancel_right₀ (pow_pos h_loc_16021 m).ne']

end Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws
