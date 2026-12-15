module

public import P.WeightSequenceData_M83083

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : BlowupSequenceOpenCover L}

def IntegralMatrixRealization (F : E.WeightSequenceData) (j : Fin F.S.r) : characteristic_locus → mem_of_coordinate_extension E.w.D (F.S.N j) :=
  fun ω => F.X.X' j ω - Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (F.X.U ω j)

def weight_sequence_function (F : E.WeightSequenceData) : E.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)

def weight_sequence_element_1 (F : E.WeightSequenceData) : E.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (fun ω => F.X.U ω j)

def weight_sequence_element_2 (F : E.WeightSequenceData) : E.w.W.M.F :=
  E.A • E.residue_family_element (fun j : Fin F.S.r => F.e j) (fun _ => F.S.nilpotent_period_map_det_norm_criterion) (fun j ω => F.X.U ω j)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution

end
