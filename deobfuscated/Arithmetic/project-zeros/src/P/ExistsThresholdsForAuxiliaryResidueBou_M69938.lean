module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.GaloisFieldMeasureCondition_M09036
public import P.DegreeBudgetBounds_M80961
public import P.AuxiliaryGaloisEstimate_M07972

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxiliaryParameterBounds.exists_thresholds_for_auxiliary_residue_bounds (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L, (∀ p b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v p b)) →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      (∀ p ∈ R.lie_102,
        (R.equivariant_residue_model p.1).b (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) ≤
            ∑ b, ((R.L' p).A : ℝ) * galois_weight_bound_2 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v p b)) + GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * R.log_q_card_factor +
              (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ∧
          GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * R.log_q_card_factor - (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
            (R.equivariant_residue_model p.1).b (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses))) ∧
      ∀ p ∈ R.selected_support, GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * R.log_q_card_factor - GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
        (R.equivariant_residue_model p.1).b (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := GaloisCompositum.auxiliary_parameter_estimate_of_galois hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := GaloisCompositum.auxiliary_galois_estimate hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_arg_5990 (le_trans (le_max_left _ _) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_arg_5990 (le_trans (le_max_right _ _) hc) eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max x₁ x₂, fun GeneratedFunctionAlgebra R hx v wed_100 X SiegelGeometryCoreHypotheses hU => ⟨?_, ?_⟩⟩
  · exact hx₁ GeneratedFunctionAlgebra R (le_trans (le_max_left _ _) hx) v wed_100 X SiegelGeometryCoreHypotheses hU
  · exact hx₂ GeneratedFunctionAlgebra R (le_trans (le_max_right _ _) hx) v wed_100 X SiegelGeometryCoreHypotheses hU

end ExtendedRiemannHypothesis_1
