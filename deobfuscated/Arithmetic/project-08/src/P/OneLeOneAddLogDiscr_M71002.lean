module

public import P.WeierstrassBoundConstant_M45620

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

open AbcStatement_1 NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg_of_number_field (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma one_le_one_add_log_discr : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma log_1728_le_eight : log 1728 ≤ 8 := by
  have h : log 1728 ≤ log (2 ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem dedekind_curve_global_estimate : dedekind_curve_global_hypothesis := by
  intro hR hT A hA F _ _ W p hΔ hp h_le_6195 h_loc_15676
  have h_loc_18029 := hA (finrank ℚ F) F rfl W hΔ
  have h_loc_12389 := hR F W p hΔ hp (by omega) h_loc_15676
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hl := one_le_one_add_log_discr (F := F)
  set l := 1 + log |(discr F : ℝ)|
  set x := ht (jInv_1 W)
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ h_le_6195
  have h_loc_19293 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h_loc_24588 := mul_le_mul_of_nonneg_right h_loc_19293 (ht_nonneg_of_number_field (jInv_1 W))
  have hmax := mul_le_mul_of_nonneg_left (le_max_right (logMinDisc_1 W) (x - log 1728))
    (by norm_num : (0 : ℝ) ≤ (1 - 5 * (1 / 3600)) / 6)
  have h_loc_3500 : 0 ≤ (A (finrank ℚ F) 3599 : ℝ) * l := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [combined_arithmetic_bound, affine_weierstrass_degree_bound, Nat.cast_ofNat] at h_loc_12389 ⊢
  push_cast
  linarith [log_1728_le_eight]

end Corollaries_1.WeierstrassArithmetic_3
