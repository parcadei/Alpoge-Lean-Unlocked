module
public import P.PeriodNeighborhood_M54826

public section

noncomputable section

namespace w_arith.AbelianHeights_1

private lemma theta_value_unit_transform {g M : ℕ} {L : Type} [Field L] (s : L →+* ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (y : Der_100 g M → L) (κ : ℂ) (hε : ∀ c, ‖ε c‖ = 1)
    (hθ : (fun c => ε c * theta_value_at_level M τ' (σ c)) = κ • (s ∘ y)) :
    (⨆ c, ‖theta_value_at_level M τ' c‖) = ‖κ‖ * ⨆ c, ‖s (y c)‖ := by
  calc (⨆ c, ‖theta_value_at_level M τ' c‖) = ⨆ c, ‖theta_value_at_level M τ' (σ c)‖ := σ.iSup_comp.symm
    _ = ⨆ c, ‖κ‖ * ‖s (y c)‖ := by
      refine iSup_congr fun c => ?_
      have h := congrFun hθ c
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h
      rw [← norm_mul, ← h, norm_mul, hε, one_mul]
    _ = ‖κ‖ * ⨆ c, ‖s (y c)‖ := (Real.mul_iSup_of_nonneg (norm_nonneg κ) _).symm

theorem complex_matrix_identity : archimedean_log_bound_of_det_bound := by
  intro g M L _ s τ' σ ε y a κ b₀ A ha hb₀ hε hθ hb hA h_loc_23040
  set Y := (τ'.map Complex.im).det with hY
  set S := ⨆ c, ‖s (y c)‖ with hS
  rw [theta_value_unit_transform s τ' σ ε y κ hε hθ] at hb
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun c => norm_nonneg _
  have h_le_7480 : 0 ≤ ‖κ‖ * S := mul_nonneg (norm_nonneg _) hS0
  have h_lt_1171 : 0 < Y := by
    by_contra h
    rw [not_lt] at h
    have : (‖κ‖ * S) ^ 4 * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h_le_7480 4) h
    linarith
  have h_lt_520 : 0 < ‖κ‖ * S := by
    rcases h_le_7480.lt_or_eq with h | h
    · exact h
    · rw [← h] at hb
      norm_num at hb
      linarith
  have h_lt_1189 : 0 < S := lt_of_le_of_ne hS0 fun h => by
    rw [← h, mul_zero] at h_lt_520
    exact lt_irrefl _ h_lt_520
  have hsa : 0 < ‖s a‖ := norm_pos_iff.mpr ((map_ne_zero s).mpr ha)
  have hpi : 0 < (2 * Real.pi) ^ g := pow_pos (by positivity) g
  have h_le_3989 : Y * (‖s a‖ * ‖κ‖ ^ 2 * (2 * Real.pi) ^ g) ^ 2 ≤ A.toReal := by
    have h := ENNReal.toReal_mono hA h_loc_23040
    have hn : ‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖ =
        ‖s a‖ * ‖κ‖ ^ 2 * (2 * Real.pi) ^ g := by
      simp [norm_pow, Complex.norm_I, abs_of_pos Real.pi_pos]
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h_lt_1171.le, ENNReal.toReal_pow,
      ENNReal.coe_toReal, coe_nnnorm, hn] at h
  have h_lt_565 : 0 < ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * b₀ / S ^ 4 :=
    div_pos (mul_pos (mul_pos (pow_pos hsa 2) (pow_pos hpi 2)) hb₀) (pow_pos h_lt_1189 4)
  have hX : ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * b₀ / S ^ 4 ≤ A.toReal := by
    rw [div_le_iff₀ (pow_pos h_lt_1189 4)]
    calc ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * b₀
        ≤ ‖s a‖ ^ 2 * ((2 * Real.pi) ^ g) ^ 2 * ((‖κ‖ * S) ^ 4 * Y) := by gcongr
      _ = Y * (‖s a‖ * ‖κ‖ ^ 2 * (2 * Real.pi) ^ g) ^ 2 * S ^ 4 := by ring
      _ ≤ A.toReal * S ^ 4 := by gcongr
  have exh_100 := Real.log_le_log h_lt_565 hX
  rw [Real.log_div (mul_pos (mul_pos (pow_pos hsa 2) (pow_pos hpi 2)) hb₀).ne'
      (pow_pos h_lt_1189 4).ne', Real.log_mul (mul_pos (pow_pos hsa 2) (pow_pos hpi 2)).ne' hb₀.ne',
    Real.log_mul (pow_pos hsa 2).ne' (pow_pos hpi 2).ne'] at exh_100
  rw [Real.log_mul hpi.ne' (Real.sqrt_pos.mpr hb₀).ne', Real.log_sqrt hb₀.le]
  simp only [Real.log_pow] at exh_100 ⊢
  push_cast at exh_100 ⊢
  linarith

end w_arith.AbelianHeights_1
