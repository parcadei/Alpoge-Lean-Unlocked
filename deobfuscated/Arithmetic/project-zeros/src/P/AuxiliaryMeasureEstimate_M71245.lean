module

public import P.HypersurfacePresentationInr_M57269
public import P.UniformizationRowSum_M60941
public import P.ExistsArithmeticSizeThreshold_M06340
public import P.BoundedFamilyComparison_M31909

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures

theorem auxiliary_measure_estimate (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
    ∃ y : GeneratedFunctionAlgebra.w.W.M.F, GeneratedFunctionAlgebra.w.IsRat y R.Z GeneratedFunctionAlgebra.D ∧
      dist y (generated_field_element R X) ≤ 2 * GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := LocalMeasures_1.auxiliary_parameter_bound_of_galois hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := LocalMeasures_1.exists_arithmetic_size_threshold (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, k₁⟩ := h₁ h_arg_5990 (le_trans (le_max_left _ _) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, k₂⟩ := h₂ h_arg_5990 (le_trans (le_max_right _ _) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max x₁ x₂, fun GeneratedFunctionAlgebra R hx X SiegelGeometryCoreHypotheses h_le_664 => ?_⟩
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have hU : siegel_uniformization_1 fun o (ν : Fin GeneratedFunctionAlgebra.N) => X (.inl ν) o :=
    LocalMeasures_1.siegel_uniformization_inl (fun o => ((fun k => X k o), fun b => SiegelGeometryCoreHypotheses b o)) h_le_664
  obtain ⟨y, hy, hdy⟩ := GeneratedFunctionAlgebra.power_family_bound (fun ν => X (.inl ν)) hU
  obtain ⟨int_109, hnum⟩ := k₂ GeneratedFunctionAlgebra R (le_trans (le_max_right _ _) hx)
  have h_loc_19040 := k₁ GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hx) (fun ν => X (.inl ν)) hU
  refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono int_109, hy.ht⟩, ?_⟩
  have height_bound_scaled_monomial : dist (GeneratedFunctionAlgebra.w.joint_coordinate_element GeneratedFunctionAlgebra.J fun ν => X (.inl ν)) (generated_field_element R X) ≤
      GeneratedFunctionAlgebra.N * (R.sc'.e * R.sc'.T ^ 2) := by
    calc dist (GeneratedFunctionAlgebra.w.joint_coordinate_element GeneratedFunctionAlgebra.J fun ν => X (.inl ν)) (generated_field_element R X)
        ≤ ∑ ν : Fin GeneratedFunctionAlgebra.N, dist (GeneratedFunctionAlgebra.w.coordinate_measure (GeneratedFunctionAlgebra.J ν) (X (.inl ν)))
            (R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inl ν))) GeneratedFunctionAlgebra.q (X (.inl ν))) :=
          LocalMeasures_1.bounded_family_comparison _ _ _
      _ ≤ ∑ h_arg_4072 : Fin GeneratedFunctionAlgebra.N, R.sc'.e * R.sc'.T ^ 2 := Finset.sum_le_sum fun ν _ => h_loc_19040 ν
      _ = GeneratedFunctionAlgebra.N * (R.sc'.e * R.sc'.T ^ 2) := by simp
  have hcard : Real.sqrt (Fintype.card (Fin GeneratedFunctionAlgebra.N)) = Real.sqrt GeneratedFunctionAlgebra.N := by simp
  calc dist y (generated_field_element R X)
      ≤ dist y (GeneratedFunctionAlgebra.w.joint_coordinate_element GeneratedFunctionAlgebra.J fun ν => X (.inl ν)) + dist (GeneratedFunctionAlgebra.w.joint_coordinate_element GeneratedFunctionAlgebra.J fun ν => X (.inl ν)) (generated_field_element R X) :=
        dist_triangle _ _ _
    _ ≤ GeneratedFunctionAlgebra.x ^ (-A) * Real.sqrt GeneratedFunctionAlgebra.N + GeneratedFunctionAlgebra.N * (R.sc'.e * R.sc'.T ^ 2) :=
        add_le_add (by rw [← hcard]; exact hdy) height_bound_scaled_monomial
    _ ≤ 2 * GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) := hnum

end LocalFieldMeasures

end ExtendedRiemannHypothesis_1
