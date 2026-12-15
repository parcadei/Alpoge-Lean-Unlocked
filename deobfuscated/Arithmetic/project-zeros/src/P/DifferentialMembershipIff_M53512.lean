module

public import P.AuxiliaryMeasureEstimate_M71245
public import P.ExistsArithmeticThreshold_M92721
public import P.AuxiliaryFieldParameterBound_M18027
public import P.ScaleErrorLeFourthPow_M95334
public import P.PolarConeDistanceBound_M74018
public import P.BoundedSumEstimate_M80302
public import P.GeneratedFunctionAlgebraBound_M46088
public import P.ConfigurationMapNormalization_M39691

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliaryParameterBounds.differential_membership_iff (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
    let δ : ℝ := (GeneratedFunctionAlgebra.x * (1 + exists_aeval_compatible_specialization R.equivariant_residue_model R.supp))⁻¹
    ∃ yp shi_101 y2 : GeneratedFunctionAlgebra.w.W.M.F,
      (GeneratedFunctionAlgebra.w.IsRat yp (R.Z ^ 20) (GeneratedFunctionAlgebra.D + GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h) ∧ isi_100 (exi_148 yp) ≤ δ ∧
        dist yp (R.padic_family_element X) ≤ GeneratedFunctionAlgebra.x ^ (-11 : ℝ) * Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) * Real.log GeneratedFunctionAlgebra.x) ∧
      (GeneratedFunctionAlgebra.w.IsRat shi_101 (R.Z ^ 20) (GeneratedFunctionAlgebra.h / GeneratedFunctionAlgebra.x) ∧ isi_100 (exi_148 shi_101) ≤ δ ∧ dist shi_101 (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ≤ (R.sc'.T)⁻¹) ∧
      (GeneratedFunctionAlgebra.w.IsRat y2 (R.Z ^ 20) (GeneratedFunctionAlgebra.h / GeneratedFunctionAlgebra.x) ∧ isi_100 (exi_148 y2) ≤ δ ∧
        dist y2 ((GeneratedFunctionAlgebra.x ^ 10).toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses) ≤ (R.sc'.T)⁻¹) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := LocalFieldMeasures.auxiliary_measure_estimate hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := LocalFieldMeasures.auxiliary_field_parameter_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := LocalFieldMeasures.exists_arithmetic_threshold_1 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := LocalFieldMeasures.exists_auxiliary_threshold (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_loc_8047, h₅⟩ := LocalFieldMeasures.generated_function_algebra_bound (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ (max c₂ (max c₃ (max c₄ h_loc_8047)))) c₆, ?_⟩
  intro h_arg_5990 hc₀ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  have hc := le_trans (le_max_left _ _) hc₀
  have h_loc_21644 : c₆ ≤ h_arg_5990 := le_trans (le_max_right _ _) hc₀
  have hc₁ : c₁ ≤ h_arg_5990 := le_trans (le_max_left _ _) hc
  have hc₂ : c₂ ≤ h_arg_5990 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ h_arg_5990 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hc₄ : c₄ ≤ h_arg_5990 := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  have h_loc_11719 : h_loc_8047 ≤ h_arg_5990 := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  obtain ⟨x₁, k₁⟩ := h₁ h_arg_5990 hc₁ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, k₂⟩ := h₂ h_arg_5990 hc₂ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₃, k₃⟩ := h₃ h_arg_5990 hc₃ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₄, k₄⟩ := h₄ h_arg_5990 hc₄ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₅, hle_110⟩ := h₅ h_arg_5990 h_loc_11719 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₆, h_loc_502⟩ := h₆ h_arg_5990 h_loc_21644 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max 1 (max x₁ (max x₂ (max x₃ (max x₄ x₅))))) x₆, ?_⟩
  intro GeneratedFunctionAlgebra R hx₀ X SiegelGeometryCoreHypotheses h_le_664 δ
  have hx := le_trans (le_max_left _ _) hx₀
  have h_le_1401 : x₆ ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx₀
  have hxs : max x₁ (max x₂ (max x₃ (max x₄ x₅))) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  have hx₁ : x₁ ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_left _ _) hxs
  have hx₂ : x₂ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxs
  have hx₃ : x₃ ≤ GeneratedFunctionAlgebra.x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hxs
  have h_loc_5082 : x₄ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  have h_le_6206 : x₅ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.q_prime.ne_zero⟩
  obtain ⟨h_lt_865, h_arg_13494, h_arg_3786, h_arg_5481, h_le_101, map_zeta_ratio, h_arg_4292, hrange, h_le_2133, hdist, h_le_5827, h_loc_1613⟩ := k₃ GeneratedFunctionAlgebra R hx₃
  obtain ⟨dedekind_valuation, double_le_scaled_pow, hc1, nor_101⟩ := hle_110 GeneratedFunctionAlgebra R h_le_6206 X SiegelGeometryCoreHypotheses h_le_664
  obtain ⟨-, -, -, hT, hA, -⟩ := h_loc_502 GeneratedFunctionAlgebra R h_le_1401
  obtain ⟨hsplit, hN, -⟩ := LocalFieldMeasures.bounded_sum_estimate R X SiegelGeometryCoreHypotheses h_le_664 hT hA
  obtain ⟨y, hyR, h_loc_14963⟩ := k₁ GeneratedFunctionAlgebra R hx₁ X SiegelGeometryCoreHypotheses h_le_664
  obtain ⟨z, h_mem_1236, h_diff_64⟩ := k₂ GeneratedFunctionAlgebra R hx₂ X SiegelGeometryCoreHypotheses h_le_664
  obtain ⟨u, h_mem_55, h_loc_23147, hud⟩ := LocalFieldMeasures.polar_cone_distance_bound_1 GeneratedFunctionAlgebra.w hyR h_mem_1236 map_zeta_ratio h_arg_4292 (hsplit ▸ hN) h_loc_14963 h_diff_64 h_lt_865 h_arg_13494
  obtain ⟨shi_101, h_le_1577, hAn, valuation_test_element⟩ := k₄ GeneratedFunctionAlgebra R h_loc_5082 (LocalFieldMeasures.padic_differential_extension R X SiegelGeometryCoreHypotheses) dedekind_valuation hc1 1 le_rfl map_zeta_ratio (LocalFieldMeasures.det_scaled_evaluation_matrix R)
    h_arg_5481 h_le_101
  obtain ⟨y2, h_loc_3341, h2n, h_loc_17252⟩ := k₄ GeneratedFunctionAlgebra R h_loc_5082 (LocalFieldMeasures.paired_coordinate_map_2 R X SiegelGeometryCoreHypotheses) double_le_scaled_pow nor_101 ((GeneratedFunctionAlgebra.x ^ 10).toNNReal) h_le_5827 h_loc_1613
    (LocalFieldMeasures.det_scaled_evaluation_matrix R) h_arg_5481 h_le_101
  refine ⟨u, shi_101, y2, ⟨?_, ?_, ?_⟩, ⟨?_, hAn, ?_⟩, ⟨?_, h2n, h_loc_17252⟩⟩
  · refine com_125.Field.Ext.IsRat.mono h_mem_55 hrange ?_
    linarith
  · exact le_trans h_loc_23147 h_arg_3786
  · rw [hsplit]; exact le_trans hud hdist
  · exact h_le_1577
  · rw [one_smul] at valuation_test_element; exact valuation_test_element
  · exact h_loc_3341

end ExtendedRiemannHypothesis_1
