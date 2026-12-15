module
public import P.NegMulErrorBound_M48366

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales

open com_125

theorem exists_scale_error_exponent (A : ℕ) : ∃ c : ℕ, ∀ (sc : RationalUltrascale) (ce : ℕ), 2 ≤ ce → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
    Θ ^ (-((A + 1 : ℕ) : ℝ)) + ((10 * r : ℝ≥0) : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 4 * √((r + 1 : ℕ) : ℝ)) +
        ((r : ℝ≥0) : ℝ) * ((1 + ((10 : ℝ≥0) : ℝ)) * (10 * √(sc.e * sc.T * ((r + 1 : ℕ) : ℝ)))) ≤
      Θ ^ (-(A : ℝ)) := by
  refine ⟨81 * (A + 4), ?_⟩
  intro sc ce hce he Θ r h_loc_3961 hΘ theta_pow_le_scale_1
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hy : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_le_3767.le, Real.rpow_natCast]
  have hy1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) = (Θ ^ (A + 1))⁻¹ := by rw [Real.rpow_neg h_le_3767.le, Real.rpow_natCast]
  have hc1 : ((10 * r : ℝ≥0) : ℝ) = 10 * r := by push_cast; ring
  have nor_101 : ((r : ℝ≥0) : ℝ) = r := by simp
  have hc3 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  have hlo_110 : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
  rw [hy, hy1, hc1, nor_101, hc3, hlo_110]
  set Q := (Θ ^ A)⁻¹ with hQ
  have h_ne_zero_368 : 0 < Q := inv_pos.2 (pow_pos h_le_3767 A)
  have h_le_3288 : (0 : ℝ) < Θ ^ 4 := pow_pos h_le_3767 4
  set u := (Θ ^ 4)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 h_le_3288
  have h_le_5124 : Θ * Θ * u ≤ 1 / 10000 := by
    have h4 : Θ * Θ * u = (Θ ^ 2)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have h_le_6251 : Θ * u ≤ 1 / 1000000 := by
    have h4 : Θ * u = (Θ ^ 3)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (1000000 : ℝ) ≤ Θ ^ 3 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have t1 : (Θ ^ (A + 1))⁻¹ ≤ Q / 100 := by
    rw [pow_succ, mul_inv, hQ]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ h_le_3767 (by norm_num)]; simpa using hΘ
    have hQ' := h_ne_zero_368.le
    rw [hQ] at hQ'
    nlinarith
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ Q * u := by
    have hme_102 : Θ ^ (81 * (A + 4)) ≤ sc.T := theta_pow_le_scale_1
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    have h_loc_15025 : -((1 / 3 : ℝ) ^ 4) = -(1 / 81 : ℝ) := by norm_num
    rw [h_loc_15025]
    calc sc.T ^ (-(1 / 81 : ℝ)) ≤ (Θ ^ (81 * (A + 4))) ^ (-(1 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos h_le_3767 _) hme_102 (by norm_num)
      _ = (Θ ^ (A + 4))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767.le, ← Real.rpow_natCast, ← Real.rpow_neg h_le_3767.le]
          congr 1
          push_cast
          ring
      _ = Q * u := by rw [pow_add, mul_inv]
  have h_loc_20242 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := Real.rpow_nonneg adj_101.le _
  have h_le_7972 : √((r : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left h_le_3767.le]
    nlinarith
  have hs1 : 0 ≤ √((r : ℝ) + 1) := Real.sqrt_nonneg _
  have t2 : 10 * (r : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 4 * √((r : ℝ) + 1)) ≤ Q / 1000 := by
    have h := mul_le_mul hlo_101 h_le_7972 hs1 (mul_nonneg h_ne_zero_368.le hu0.le)
    have h' : 10 * (r : ℝ) * (prime_power_residue_family_condition.neg_mul_error_bound sc 4 * √((r : ℝ) + 1)) ≤ 10 * Θ * (Q * u * Θ) :=
      mul_le_mul (by linarith) h (mul_nonneg h_loc_20242 hs1) (by linarith)
    have h'' : 10 * Θ * (Q * u * Θ) = 10 * Q * (Θ * Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left h_le_5124 (by linarith : (0 : ℝ) ≤ 10 * Q)
    linarith
  have h_loc_6344 : sc.e * sc.T ≤ sc.T⁻¹ := by
    have h2 : sc.T ^ 2 ≤ sc.T ^ ce := pow_le_pow_right₀ pol_110 hce
    rw [he, inv_mul_le_iff₀ (pow_pos adj_101 ce)]
    calc sc.T = sc.T ^ 2 * sc.T⁻¹ := by rw [sq, mul_assoc, mul_inv_cancel₀ adj_101.ne', mul_one]
      _ ≤ sc.T ^ ce * sc.T⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 adj_101.le)
  have h_loc_21124 : sc.T⁻¹ ≤ (Θ ^ (2 * A + 10))⁻¹ := by
    have h1 : Θ ^ (2 * A + 10) ≤ Θ ^ (81 * (A + 4)) := pow_le_pow_right₀ h_le_5806 (by omega)
    exact inv_anti₀ (pow_pos h_le_3767 _) (h1.trans theta_pow_le_scale_1)
  have det_eq_weight_two_minor : √(sc.e * sc.T * ((r : ℝ) + 1)) ≤ Q * u := by
    rw [Real.sqrt_le_left (mul_nonneg h_ne_zero_368.le hu0.le)]
    have rea_104 : (r : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
    have h_le_8340 : 0 ≤ sc.e * sc.T := mul_nonneg sc.ramification_index_pos.le adj_101.le
    calc sc.e * sc.T * ((r : ℝ) + 1) ≤ (Θ ^ (2 * A + 10))⁻¹ * Θ ^ 2 :=
          mul_le_mul (h_loc_6344.trans h_loc_21124) rea_104 (by linarith) (inv_nonneg.2 (pow_pos h_le_3767 _).le)
      _ = (Q * u) ^ 2 := by
          rw [hQ, hu]
          field_simp
          ring
  have matrix_submodule_bound_combined : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Q / 1000 := by
    have hs0 : 0 ≤ √(sc.e * sc.T * ((r : ℝ) + 1)) := Real.sqrt_nonneg _
    have h' : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Θ * (110 * (Q * u)) := by
      have := mul_le_mul_of_nonneg_left det_eq_weight_two_minor (by norm_num : (0 : ℝ) ≤ 110)
      exact mul_le_mul h_loc_3961 (by linarith) (by positivity) (by linarith)
    have h'' : Θ * (110 * (Q * u)) = 110 * Q * (Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left h_le_6251 (by linarith : (0 : ℝ) ≤ 110 * Q)
    linarith
  linarith

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales
