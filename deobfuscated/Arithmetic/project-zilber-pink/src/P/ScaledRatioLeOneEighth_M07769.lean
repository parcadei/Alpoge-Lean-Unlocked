module
public import P.PeriodUniformization_M74610
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.FiniteModificationOfImage_M24890
public import P.ExistsWeightApproximation_M98102
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.PrimePowerSumEqSumComponents_M87564
public import P.WeightedFiberComparison_M05796
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.FinitePointModificationCongr_M12300
public import P.DistNormalizedEqAbsShift_M03228
public import P.DistNormalizeLeOfZero_M88122
public import P.WeightedValueEqProjection_M05780

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_ratio_le_one_eighth {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_loc_24386 : 0 < X := by linarith
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h_le_3515 : 0 ≤ X ^ 7 := by positivity
  have key : 1280000 * X ^ 7 ≤ Λ := by
    have h_loc_24669 : (1280000 : ℝ) ≤ X ^ 3 := le_trans (by norm_num) h3
    calc 1280000 * X ^ 7 ≤ X ^ 3 * X ^ 7 := mul_le_mul_of_nonneg_right h_loc_24669 h_le_3515
      _ = X ^ 10 := by ring
      _ ≤ Λ := hΛ
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 6 * (64 * X) = 1280000 * X ^ 7 := by ring
  linarith only [h1, e2, key]

theorem incidence_entry_norm_le (a : ℤ) (i i' : Fin 2) :
    NumberField.house (((weighted_incidence_operator ((a : ℤ) : 𝓞 L)) i i' : 𝓞 L) : L) ≤ |(a : ℝ)| + 1 := by
  have h0 := NumberField.house_intCast (K := L) 0
  have h1 := NumberField.house_intCast (K := L) 1
  have ha := NumberField.house_intCast (K := L) (-a)
  simp only [Int.cast_zero, abs_zero, Int.cast_one, abs_one, Int.cast_neg, abs_neg] at h0 h1 ha
  have hab := abs_nonneg (a : ℝ)
  fin_cases i <;> fin_cases i' <;> simp [weighted_incidence_operator, h0, h1, ha] <;> linarith

theorem incidence_minor_eq_sub (a a' : ℤ) :
    weighted_incidence_operator ((a : ℤ) : 𝓞 L) 0 0 * weighted_incidence_operator ((a' : ℤ) : 𝓞 L) 0 1 - weighted_incidence_operator ((a : ℤ) : 𝓞 L) 0 1 * weighted_incidence_operator ((a' : ℤ) : 𝓞 L) 0 0 =
      (((a - a' : ℤ)) : 𝓞 L) := by
  simp [weighted_incidence_operator]
  ring

theorem common_parameter_bounds {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

theorem le_one_of_sq_le_half_1 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem adjoint_dimension_estimate {Hn k GradedDomain : ℕ} {T R B Adj_101 : ℝ} (h_lt_1015 : (0 : ℝ) < Hn) (h_loc_23798 : (0 : ℝ) < k) (h_lt_1189 : 0 < Adj_101)
    (h_le_7429 : Real.log Hn ≤ T) (h_loc_5714 : (GradedDomain : ℝ) ≤ R) (coefficient_linear_map_3 : (k : ℝ) + T + R + B + 1 ≤ Adj_101) (hB0 : 0 ≤ B)
    (h_le_706 : (k : ℝ) * GradedDomain ≤ Adj_101) (val_151 : (1 : ℝ) ≤ k) (hlo_118 : 0 ≤ R) :
    Real.log (2 * Hn * k * GradedDomain) ≤ Adj_101 ∧ Real.log (2 * Hn * ((k : ℝ) * GradedDomain + 1)) ≤ 2 * Adj_101 := by
  have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hL : Real.log (2 * Hn * k * GradedDomain) ≤ Adj_101 := by
    rcases Nat.eq_zero_or_pos GradedDomain with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact h_lt_1189.le
    · have h_loc_15998 : (1 : ℝ) ≤ GradedDomain := by exact_mod_cast hpos
      rw [Real.log_mul (mul_pos (mul_pos      two_pos h_lt_1015) h_loc_23798).ne' (lt_of_lt_of_le one_pos h_loc_15998).ne',
        Real.log_mul (mul_pos two_pos         h_lt_1015).ne' h_loc_23798.ne', Real.log_mul two_ne_zero h_lt_1015.ne']
      have transcendence_basis_specialization_step := Real.log_le_sub_one_of_pos h_loc_23798
      have mul_mem_both := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_loc_15998)
      linarith only [exists_square_decomposition_of_quartic, transcendence_basis_specialization_step, mul_mem_both, h_le_7429, h_loc_5714, coefficient_linear_map_3, hB0]
  have hL2 : Real.log (2 * Hn * ((k : ℝ) * GradedDomain + 1)) ≤ 2 * Adj_101 := by
    have hp1 : (0 : ℝ) < (k : ℝ) * GradedDomain + 1 := by positivity
    rw [Real.log_mul (mul_pos two_pos h_lt_1015).ne' hp1.ne', Real.log_mul two_ne_zero h_lt_1015.ne']
    have exi_119 := Real.log_le_sub_one_of_pos hp1
    linarith only [exists_square_decomposition_of_quartic, exi_119, h_le_7429, h_le_706, coefficient_linear_map_3, val_151, hlo_118, hB0]
  exact ⟨hL, hL2⟩

theorem adjoint_scale_estimate {D c B Adj_101 K Λ k T R : ℝ} (hK : K = 1 / (8 * Adj_101)) (h_le_1862 : 300 ≤ Adj_101) (hΛ : Adj_101 ^ 10 ≤ Λ)
    (h_le_5340 : c ≤ Adj_101) (coefficient_linear_map_3 : k + T + R + B + 1 ≤ Adj_101) (val_151 : 1 ≤ k) (hlo_118 : 0 ≤ R) (adj_101 : 0 ≤ T) (hS1 : 1 ≤ Adj_101)
    (root_relations : Adj_101 ≤ Adj_101 ^ 4) (h_loc_5487 : 0 ≤ D) (h_loc_3902 : D ≤ Adj_101) (h_lt_1189 : 0 < Adj_101) :
    D * (B + 4 * Adj_101 ^ 4 + c * Adj_101 * (2 * Adj_101 / (1 / 4))) / (K * Λ) ≤ 1 / 8 := by
  rw [hK]
  refine scaled_ratio_le_one_eighth h_le_1862 hΛ ?_
  have e : c * Adj_101 * (2 * Adj_101 / (1 / 4)) = c * (8 * Adj_101 ^ 2) := by ring
  have h_loc_9582 : c * (8 * Adj_101 ^ 2) ≤ Adj_101 * (8 * Adj_101 ^ 2) := mul_le_mul_of_nonneg_right h_le_5340 (by positivity)
  have h_le_7893 : B ≤ Adj_101 := by linarith only [coefficient_linear_map_3, val_151, hlo_118, adj_101]
  have neg_three_quarters_lt_im : Adj_101 ^ 3 ≤ Adj_101 ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have spe_100 : Adj_101 * (8 * Adj_101 ^ 2) = 8 * Adj_101 ^ 3 := by ring
  have combine_arithmetic_bounds : B + 4 * Adj_101 ^ 4 + c * Adj_101 * (2 * Adj_101 / (1 / 4)) ≤ 13 * Adj_101 ^ 4 := by
    linarith only [e, h_loc_9582, spe_100, neg_three_quarters_lt_im, h_le_7893, root_relations]
  have h1 := mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_loc_5487
  have h2 : D * (13 * Adj_101 ^ 4) ≤ Adj_101 * (13 * Adj_101 ^ 4) := mul_le_mul_of_nonneg_right h_loc_3902 (by positivity)
  have integral_polynomial_hypothesis_of_aux_conditions : Adj_101 * (13 * Adj_101 ^ 4) = 13 * Adj_101 ^ 5 := by ring
  have h_le_210 : Adj_101 ^ 5 ≤ Adj_101 ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith only [h1, h2, integral_polynomial_hypothesis_of_aux_conditions, h_le_210, pow_nonneg h_lt_1189.le 6]

theorem quadratic_scale_estimate {k r s c l S B : ℝ} (h_le_5340 : c ≤ S) (hsq : (k * r) ^ 2 ≤ S ^ 2) (h_lt_1189 : 0 < S)
    (h_ne_85 : 1 ≤ c) (hL : l ≤ S) (h_loc_22266 : s ≤ k * B) (hBS : k * B ≤ S) (h_le_706 : k * r ≤ S) (hs0 : 0 ≤ s)
    (hlo_200 : 0 ≤ c * (k * r) ^ 2 * l) :
    2 * k * r * (s + c * (k * r) ^ 2 * l) ≤ 2 * S * (S + S ^ 4) := by
  have ha : c * (k * r) ^ 2 * l ≤ S * S ^ 2 * S := by
    have hb : c * (k * r) ^ 2 ≤ S * S ^ 2 := mul_le_mul h_le_5340 hsq (sq_nonneg _) h_lt_1189.le
    have hc0 : 0 ≤ c * (k * r) ^ 2 := mul_nonneg (by linarith only [h_ne_85]) (sq_nonneg _)
    calc c * (k * r) ^ 2 * l ≤ c * (k * r) ^ 2 * S := mul_le_mul_of_nonneg_left hL hc0
      _ ≤ S * S ^ 2 * S := mul_le_mul_of_nonneg_right hb h_lt_1189.le
  have e : S * S ^ 2 * S = S ^ 4 := by ring
  have combine_arithmetic_bounds : s + c * (k * r) ^ 2 * l ≤ S + S ^ 4 := by linarith only [ha, e, h_loc_22266, hBS]
  have h_loc_4741 : 2 * k * r ≤ 2 * S := by linarith only [h_le_706]
  calc _ ≤ 2 * S * (s + c * (k * r) ^ 2 * l) :=
        mul_le_mul_of_nonneg_right h_loc_4741 (by linarith only [hs0, hlo_200])
    _ ≤ 2 * S * (S + S ^ 4) := mul_le_mul_of_nonneg_left combine_arithmetic_bounds (by linarith only [h_lt_1189])

end com_125.Field.Quantitative_1
