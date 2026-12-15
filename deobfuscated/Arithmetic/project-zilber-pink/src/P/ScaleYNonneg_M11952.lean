module
public import P.AuxiliarySizeBounds_M63914

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem RationalUltrascale.scale_y_nonneg_1 (sc : RationalUltrascale) : 0 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [h0, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h2 := (sc.exists_computable_growth_exponent P hP).2
  have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

namespace PrimeBoundParameters

theorem AuxiliarySizeBounds.mono {L : PrimeBoundParameters} {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {Lp : ℕ} {t : Tow_100 g Lp}
    {G₀ e₀ ε₀ : ℝ} (h : L.AuxiliarySizeBounds c' sc g t G₀ e₀ ε₀) : L.AuxiliarySizeBounds c sc g t G₀ e₀ ε₀ := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have ten_101 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ pol_110 hcc
  obtain ⟨⟨he, hτ⟩, hK, parabolic_lie_automorphism_exp_of_nilpotent_ad, hβ, hlo, hΛ, hfl, h_loc_5707, hY⟩ := h.log_terms_le_fractional_powers
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) hβ
  have h_mem_2083 : 1 ≤ g.β * sc.T := by nlinarith
  have h_exists_94 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_2083 hcc
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) ten_101
  refine { h with
    log_terms_le_fractional_powers := ⟨⟨le_trans he hinv, hτ⟩, hK, parabolic_lie_automorphism_exp_of_nilpotent_ad, le_trans ten_101 hβ, le_trans h_exists_94 hlo, le_trans h_exists_94 hΛ, hfl,
      ?_, hY⟩
    prime_power_scale_le := le_trans ten_101 h.prime_power_scale_le
    scaled_product_le_1 := le_trans (mul_le_mul_of_nonneg_left h_exists_94 (pow_nonneg sc.scale_y_nonneg_1 _)) h.scaled_product_le_1 }
  intro P hP
  obtain ⟨h1, h2⟩ := h_loc_5707 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end PrimeBoundParameters
end com_125
