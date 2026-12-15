module

public import P.DisjointAverageNormDistBounds_M85473

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices)

def distinguished_measure_vector : E.w.W.M.F := prime_power_fiber_scaling_finset_sum Finset.univ fun k => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound k)

def exists_polynomial_lift_with_support (j : Fin F.M) : characteristic_locus → mem_of_coordinate_extension E.w.D F.q := E.add_residue_representatives F.X (F.sequence_index_bound j)

def evaluate_weight_sequence (X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D F.q) : E.w.W.M.F := E.ℛ.pow_100 F.y F.q X₀ ⊞₂ F.distinguished_filtration

def residue_relative_derivation (X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D F.q) : E.w.W.M.F :=
  (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q X₀ ⊞₂ distinguished_measure_vector F) ⊞₂ E.ℛ.pow_100 F.c F.q X₀



end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

end
