module

public import P.IntegralMatrixRealization_M20465

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : BlowupSequenceOpenCover L}

def u₀ (F : E.WeightSequenceData) : E.w.W.M.F :=
  E.residue_family_element (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def coordinate_image (F : E.WeightSequenceData) : E.w.W.M.F := (E.A)⁻¹ • weight_sequence_function F

theorem mul_vec_eq_derivative_sum (F : E.WeightSequenceData) : F.u = E.A • u₀ F := rfl

theorem witt_coefficient_ne_zero (E : BlowupSequenceOpenCover L) : E.A ≠ 0 := by
  have hb : 0 < E.g.β := E.g.beta_condition
  have int_109 : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
  intro h
  have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [BlowupSequenceOpenCover.A, NNReal.coe_zero, Real.coe_toNNReal _ (mul_pos hb int_109).le] at h'
  exact (mul_pos hb int_109).ne' h'

theorem smul_coordinate_image (F : E.WeightSequenceData) : E.A • (u₀ F ⊞₂ coordinate_image F) = F.u ⊞₂ weight_sequence_function F := by
  rw [MetricCone.smul_metric_cone_box, coordinate_image, smul_smul, mul_inv_cancel₀ (witt_coefficient_ne_zero E), one_smul, mul_vec_eq_derivative_sum]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7

end
