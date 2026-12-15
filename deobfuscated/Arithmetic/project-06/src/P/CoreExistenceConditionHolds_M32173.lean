import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

noncomputable section
namespace w_arith.E.RationalUltrascale

theorem le_tenth_root_of_pow_le {x J : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ J) : x ≤ J ^ (1 / 10 : ℝ) := by
  calc x = (x ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = J ^ (1 / 10 : ℝ) := by norm_num

theorem core_existence_condition_holds : core_existence_condition := by
  intro _ A d n S b C J t Q h
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast h.hundred_le_Q
  have h_loc_3705 : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
  have h_loc_14596 : (4000 : ℝ) ≤ t := by linarith [h.two_le_order, hsq, h2]
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have exc_101 : (0 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.exi_138.twenty_le_exponent
  have h_loc_1890 : (1 : ℝ) ≤ t ^ b := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have level_ne_one : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have exc_100 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    linarith
  have hp : (t ^ (b + 30)) ^ 10 ≤ J := by
    rw [← pow_mul, Nat.mul_comm]; exact h.exi_138.parameter_pow_le
  have hx : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := le_tenth_root_of_pow_le (by positivity) hp
  have blo_104 : (0 : ℝ) < J := by linarith [h.exi_138.scale_power_mul_succ_le]
  refine ⟨h_loc_14596, (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hb).trans level_ne_one, ?_, hx, ?_⟩
  · have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := mul_le_mul_of_nonneg_right exc_100 (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  · have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log blo_104).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.exi_138.derivation_bound_of_gauss_valuation
    rw [Real.exp_neg]
    exact inv_anti₀ blo_104 hle

end w_arith.E.RationalUltrascale
