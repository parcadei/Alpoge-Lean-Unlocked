module
public import P.ExistsComputableBound_M47836
public import P.DistLeOfRareResidueError_M97387

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem extension_finite_condition (h : Ext L) : generated_sublattice_approximation h.W := h.dense

def sum_index_at (h : Ext L) : ExtendedRiemannHypothesis_1.LocallyPermutationInducedMap h where
  φ := field_transform_1 (extension_finite_condition h)
  spec := exists_action_on_supported_elements (extension_finite_condition h)

end ExtendedRiemannHypothesis_1.Sub_100
