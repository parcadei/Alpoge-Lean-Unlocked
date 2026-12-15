module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ExistsLargeGeneratedParameter_M64965
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis.GaloisCorrespondence

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_eventual_algebra_threshold :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ p ∈ R.selected_support, ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      (R.equivariant_residue_model p.1).compact_chart_density_gluing ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) = 0 ∧
        dist ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o ≤ GeneratedFunctionAlgebra.a₀ * Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := ExtendedRiemannHypothesis_1.ArchimedeanEstimates.exists_generated_function_threshold (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ h_arg_5990 h_arg_5637 eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨x₀, fun GeneratedFunctionAlgebra R hx p _ X SiegelGeometryCoreHypotheses h_le_664 => ⟨?_, ?_⟩⟩
  · exact ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.filtration_projection_properties (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)).2.1
  · calc dist ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) ProjectiveKobayashiChain.o
          = dist ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)) ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent 0) :=
            congrArg (dist ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses))) (R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.valuation_transform_zero.symm
      _ ≤ dist (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) 0 :=
          ((R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.filtration_projection_properties _ _).1.trans
            (Mri_100.dist_normalize_le_of_zero (R.equivariant_residue_model p.1).exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _ _)
      _ = isi_100 (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) := rfl
      _ ≤ GeneratedFunctionAlgebra.a₀ * Real.sqrt GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.x ^ 4 := hx₀ GeneratedFunctionAlgebra R hx X SiegelGeometryCoreHypotheses h_le_664

end ExtendedRiemannHypothesis_1.GaloisPrimeAnalysis.GaloisCorrespondence
