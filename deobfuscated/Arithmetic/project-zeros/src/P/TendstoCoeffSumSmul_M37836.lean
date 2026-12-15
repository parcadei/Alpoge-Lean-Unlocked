module

public import P.IntegralMatrixRealization_M20465

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

def weight_sequence_value (F : E.WeightSequenceData) (i : ℕ) : E.w.W.M.F :=
  if h : i < F.S.r then E.ℛ.pow_100 (F.e i) F.S.nilpotent_period_map_det_norm_criterion (fun ω => F.X.U ω ⟨i, h⟩) else 0

def tendsto_coeff_sum_smul (F : E.WeightSequenceData) (j : ℕ) : E.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range (F.S.r - j)) fun i => weight_sequence_value F (i + j)

def wt (F : E.WeightSequenceData) (j : ℕ) : E.w.W.M.F := tendsto_coeff_sum_smul F (j + 1) ⊞₂ (E.A)⁻¹ • F.weight_sequence_field_element

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies

end
