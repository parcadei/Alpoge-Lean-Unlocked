module

public import P.AuxiliaryParameterGaloisBound_M08347
public import P.GaloisAuxiliaryParameterEstimate_M57559

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliaryParameterBounds.auxiliary_bound_of_induction (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∃ v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L, (∀ p b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v p b)) ∧
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      (∀ p ∈ R.lie_102,
        ∑ b, (((R.L' p).A : ℝ) * galois_weight_bound_2 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v p b)) + (R.L' p).PairedCoordinateIndices (R.local_polynomial_bounds p.1 p.2 b)) -
            (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
          (R.equivariant_residue_model p.1).b (R.padic_family_element X) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses))) ∧
      ∀ p ∈ R.selected_support,
        ∑ ν : Fin GeneratedFunctionAlgebra.N, (R.r' * GeneratedFunctionAlgebra.a₀ * interval_log_integral (Real.log GeneratedFunctionAlgebra.x) (R.S (.inl ν)) -
            GeneratedFunctionAlgebra.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log GeneratedFunctionAlgebra.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.a₀ * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
          (R.equivariant_residue_model p.1).b (R.padic_family_element X) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := AuxiliaryParameterBounds.auxiliary_parameter_galois_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxiliaryParameterBounds.galois_auxiliary_parameter_estimate hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_arg_5990 (le_of_max_le_left hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_arg_5990 (le_of_max_le_right hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max x₁ x₂, fun GeneratedFunctionAlgebra R hx => ?_⟩
  obtain ⟨v, wed_100, hg⟩ := hx₁ GeneratedFunctionAlgebra R (le_of_max_le_left hx)
  exact ⟨v, wed_100, fun X SiegelGeometryCoreHypotheses h_le_664 => ⟨hg X SiegelGeometryCoreHypotheses h_le_664, hx₂ GeneratedFunctionAlgebra R (le_of_max_le_right hx) X SiegelGeometryCoreHypotheses h_le_664⟩⟩

end ExtendedRiemannHypothesis_1
