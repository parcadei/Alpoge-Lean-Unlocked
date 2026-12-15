module
public import P.StepValuationComparison_M28129
public import P.SublatticeWeightTop_M83406
public import P.GeneratedSublatticeOfWeightParity_M94130
public import P.ExistsUniformHeightLowerBound_M64625
public import P.EventuallyCommonZeroCondition_M35098
public import P.LocalizedIndicatorWeightSubEq_M07097

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace AdelicHeight
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem exists_uniform_integral_height_bound : ∃ c : ℝ, ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k), E.uniform_polynomial_criterion (0, 1) →
    h.height_1 (E.exi_113 (0, 1)) ≤ ∑ v, h.height_1 (E.z v) + c * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) := by
  obtain ⟨c₁, hc₁, exists_square_parameter_configuration⟩ := GaloisSubgroup.exists_statistic_increment_bound h
  obtain ⟨c₂, hc₂, htop⟩ := GaloisNormBounds.exists_uniform_height_lower_bound h
  refine ⟨c₂ + 8 * c₁, fun {k} E h₀ => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hlo_118 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have hA : 2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ≤ 2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1) := by nlinarith
  have hB : (0 : ℝ) ≤ 2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by positivity
  have hsq := pow_le_pow_left₀ hB hA 2
  have hsum : h.height_1 (E.exi_113 (0, 1)) =
      ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), -h.finite_model_statistic ((E.map_111 (j + 1)).map (weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) (j + 1))) := by
    have h1 := AdelicMeasure_6.step_valuation_comparison h E h₀.1
    rw [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 h₀] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PrimeMatrixMethods.filtration_map_binary_row E.toData_1 h₀ j]
  have h0 : h.finite_model_statistic (E.map_111 0) = 0 := by
    have : E.map_111 0 = ⊤ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
    exact Ext.sublattice_weight_top h.toExt
  have h_loc_5629 : ∀ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
      -h.finite_model_statistic ((E.map_111 (j + 1)).map (weighted_atlas_transform.binary_monomial_row ((0 : L), (1 : L)) (j + 1))) ≤
        (h.finite_model_statistic (E.map_111 j) - h.finite_model_statistic (E.map_111 (j + 1))) + c₁ * (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) * (2 * X) := by
    intro j hj
    have hj' : j + 1 ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := Finset.mem_range.1 hj
    have h_lt_840 : (j : ℝ) + 1 ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hpos : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have exh_100 : Real.log (2 * ((j : ℝ) + 1)) ≤ 2 * X := by
      calc Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log ((2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) ^ 2) :=
            Real.log_le_log hpos (by nlinarith)
        _ = 2 * X := by rw [Real.log_pow, hX]; push_cast; ring
    have hlo_200 : 0 ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    have hm : c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1)) ≤ c₁ * (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) * (2 * X) := by
      have hmm := mul_le_mul h_lt_840 exh_100 hlo_200 (by positivity)
      calc c₁ * ((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))
          = c₁ * (((j : ℝ) + 1) * Real.log (2 * ((j : ℝ) + 1))) := by ring
        _ ≤ c₁ * ((2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) * (2 * X)) := mul_le_mul_of_nonneg_left hmm hc₁
        _ = c₁ * (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) * (2 * X) := by ring
    have hs := exists_square_parameter_configuration E h₀ j
    linarith
  have h_mem_1115 : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (h.finite_model_statistic (E.map_111 j) - h.finite_model_statistic (E.map_111 (j + 1))) =
      h.finite_model_statistic (E.map_111 0) - h.finite_model_statistic (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) :=
    Finset.sum_range_sub' (fun j => h.finite_model_statistic (E.map_111 j)) _
  have hle := Finset.sum_le_sum h_loc_5629
  rw [Finset.sum_add_distrib, h_mem_1115, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h0] at hle
  have hcast : ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) = 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by push_cast; ring
  rw [hcast] at hle
  have ht := htop E
  have e1 : 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (c₁ * (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) * (2 * X)) = 8 * c₁ * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * X) := by ring
  have e2 : (c₂ + 8 * c₁) * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * X = c₂ * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * X) + 8 * c₁ * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * X) := by
    ring
  have spe_100 : c₂ * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * X = c₂ * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * X) := by ring
  rw [hsum, e2]
  rw [e1] at hle
  rw [spe_100] at ht
  linarith

end AdelicHeight
end com_125.Field
