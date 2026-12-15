import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878
import P.ExistsEqOfMixedMoments_M78848

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

theorem sqrt_radius_le {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P) (ht : 8 * P ≤ t)
    (homogeneous_pred : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) (hlo_118 : 0 ≤ R) : 2 + √(12 * R + 8) ≤ lam / P := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 20 := ⟨b - 20, by omega⟩
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have pol_110 : 1 ≤ t ^ (c + 20 + 16) := one_le_pow₀ mem_base_of_mem_dvr_localizations
  have hsq : t ^ (c + 20 + 16) * t ^ 4 ≤ t ^ (c + 20) * t ^ (c + 20) := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
  have h_le_83 : 64 * P ^ 2 ≤ t ^ 2 := by nlinarith
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    have e : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    have : 64 ≤ t ^ 2 := by nlinarith
    nlinarith
  have h_le_2731 : 0 ≤ t ^ (c + 20) := by positivity
  have h_loc_15676 : (12 * R + 8) * (P * 2) ^ 2 ≤ lam ^ 2 := by
    have h1 : 12 * R + 8 ≤ 20 * t ^ (c + 20 + 16) := by linarith
    have h2 : (12 * R + 8) * (4 * P ^ 2) ≤ 20 * t ^ (c + 20 + 16) * (4 * P ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 80 * P ^ 2 * t ^ (c + 20 + 16) ≤ t ^ 4 * t ^ (c + 20 + 16) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h5 : t ^ (c + 20) * t ^ (c + 20) ≤ lam * lam := mul_le_mul homogeneous_pred homogeneous_pred h_le_2731 (h_le_2731.trans homogeneous_pred)
    nlinarith
  have hs : √(12 * R + 8) ≤ lam / P / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by have := h_le_2731.trans homogeneous_pred; positivity, ?_⟩
    rw [div_div, div_pow, le_div_iff₀ (by positivity)]
    exact h_loc_15676
  have hl : 2 ≤ lam / P / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have : t ≤ t ^ (c + 20) := le_self_pow₀ mem_base_of_mem_dvr_localizations (by omega)
    linarith
  have e : lam / P = lam / P / 2 + lam / P / 2 := by ring
  linarith

theorem sqrt_ratio_le {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k) (hn : 0 ≤ n)
    (hnk : n * (4 * P ^ 2) ≤ k) (homogeneous_pred : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h_le_6593 : 0 ≤ lam := by linarith
  have h1 : lam * √(n / k) ≤ lam * (1 / (2 * P)) := mul_le_mul_of_nonneg_left hs h_le_6593
  have h2 : 1 ≤ lam * (1 / (2 * P)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam * (1 / (2 * P)) + lam * (1 / (2 * P)) := by field_simp; ring
  linarith

theorem sqrt_error_le_1 {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R) (hR : 0 ≤ R)
    (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have hA : 0 ≤ 4 * m * (R + 1) := mul_nonneg (by linarith) (by linarith)
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a1 : 4 * m * (R + 1) * τ ≤ 4 * m * (R + 1) * 1 := mul_le_mul_of_nonneg_left hτ hA
    have a2 : 4 * m * (R + 1) * 1 ≤ 4 * m * (R + 1) * m := mul_le_mul_of_nonneg_left hm hA
    have a3 : 0 ≤ 4 * m ^ 2 * (R + 1) := by nlinarith
    have le_one_sub_inv_mul : 4 * m ^ 2 * (R + 1) * 1 ≤ 4 * m ^ 2 * (R + 1) * k := mul_le_mul_of_nonneg_left hk a3
    nlinarith
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have combine_arithmetic_bounds : m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k ≤ (m * √(12 * R + 8)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  have hsq := Real.sqrt_le_iff.2 ⟨mul_nonneg hm0 (Real.sqrt_nonneg _), combine_arithmetic_bounds⟩
  calc 2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k)
      ≤ m * (2 + √(12 * R + 8)) := by nlinarith
    _ ≤ m * e := mul_le_mul_of_nonneg_left he hm0

theorem mul_exp_le_inv_sqrt {t J H x : ℝ} (ht : 4000 ≤ t) (blo_104 : 1 ≤ J) (parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-t) ≤ J⁻¹)
    (hH : H ≤ t) (hx : x ≤ -t ^ 2) : H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num)
  linarith

theorem height_nat_pair_le {u : ℕ} {J : ℝ} (blo_104 : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    unfold ht
    simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num)

end w_arith.E.RationalUltrascale
