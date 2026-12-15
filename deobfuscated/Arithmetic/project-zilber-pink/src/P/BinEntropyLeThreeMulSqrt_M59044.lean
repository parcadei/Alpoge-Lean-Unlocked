module
public import P.AuxiliarySizeBounds_M77306
public import P.NonnegOfInvariantApproximation_M63565
public import P.ScaleYNonneg_M11952
public import P.ApproximationExponentLe_M83637

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace com_125.Field.GaloisEstimates

theorem bin_entropy_le_three_mul_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := com_125.mul_log_inv_le_sqrt h0
  have hb := com_125.one_sub_mul_log_inv_le (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem approximation_exponent_le_twice {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ u ^ 4)
    (h_loc_6446 : x * T ≤ u ^ 2) : com_125.exists_uniform_approximation_exponent x T ≤ 2 * u := by
  unfold com_125.exists_uniform_approximation_exponent
  have hb := bin_entropy_le_three_mul_sqrt h0 h12
  have hsx : √x ≤ u ^ 2 := by
    rw [show u ^ 2 = √((u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 2 * u = √((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

end com_125.Field.GaloisEstimates

namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliarySizeBounds.auxiliary_size_estimate {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset} {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale}
    {g : FiniteSetWithZeroAndFinset} {p₀ : PadicComplexValuation L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.AuxiliarySizeBounds w c' sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have ten_101 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ pol_110 hcc
  have h_le_1699 : 1 ≤ g.β := le_trans (one_le_pow₀ pol_110) h.log_terms_le_fractional_powers.1.2.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := by nlinarith
  have h_exists_94 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_2083 hcc
  exact { h with
    log_terms_le_fractional_powers := ⟨com_125.FiniteMeasureScaleBounds.mono hcc h.log_terms_le_fractional_powers.1, com_125.Field.Quantitative_1.FlatUltrafilterModel.finite_ball_scale_bound.finite_ball_condition_of_le w h.log_terms_le_fractional_powers.2 pol_110 hcc⟩
    prime_power_scale_le := le_trans ten_101 h.prime_power_scale_le
    scaled_product_le_1 := le_trans (mul_le_mul_of_nonneg_left h_exists_94 (pow_nonneg sc.scale_y_nonneg_1 _)) h.scaled_product_le_1 }

end com_125.Field.IntegralBasisPrimeParameters
