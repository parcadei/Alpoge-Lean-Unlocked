module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.FinitePolynomialSystemEstimate_M26091

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem joint_uniformization_of_indices {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) (j : Fin F.M) :
    siegel_uniformization_1 fun ω => (exists_polynomial_lift_with_support F j ω, fun k => F.sequence_index_bound k ω) := by
  exact siegel_uniformization_1.siegel_uniformization_add_right_function F.eventually_norm_sub_fderiv_le_second_variable fun xs : Fin F.M → mem_of_coordinate_extension E.w.D F.q₁ => fun d => (((xs j d).val : ℕ) : ZMod F.q)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

end
