module

public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

namespace LocalFieldMeasures

variable (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

def generated_field_element (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) : GeneratedFunctionAlgebra.w.W.M.F :=
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  prime_power_fiber_scaling_finset_sum Finset.univ fun ν : Fin GeneratedFunctionAlgebra.N => R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inl ν))) GeneratedFunctionAlgebra.q (X (.inl ν))

def differential_coordinate_element (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) : GeneratedFunctionAlgebra.w.W.M.F :=
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  prime_power_fiber_scaling_finset_sum Finset.univ fun bi : Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis => R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S (.inr bi))) GeneratedFunctionAlgebra.q (X (.inr bi))

def padic_differential_extension (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') :
    characteristic_locus → (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) :=
  fun o k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o

def paired_coordinate_map_2 (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') :
    characteristic_locus → (Fin GeneratedFunctionAlgebra.I → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D (Q ^ R.r')) × (R.FinitePadicDifferentialData → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) :=
  fun o => ((fun b => basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (Q ^ R.r') (GeneratedFunctionAlgebra.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)), fun k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o)

def det_scaled_evaluation_matrix : ℝ := (GeneratedFunctionAlgebra.x * (1 + exists_aeval_compatible_specialization R.equivariant_residue_model R.supp))⁻¹

def hypersurface_presentation_inr : ℝ := min (det_scaled_evaluation_matrix R) (GeneratedFunctionAlgebra.x ^ (-14 : ℝ))

end LocalFieldMeasures


end ExtendedRiemannHypothesis_1
