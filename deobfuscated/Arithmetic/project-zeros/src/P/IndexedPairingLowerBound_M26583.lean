module

public import P.DistLeOfRareResidueError_M97387
public import P.DifferenceEqThreshold_M82560
public import P.SelfPairingsEquivariant_M95018
public import P.ExistsRealSeparatingElement_M76954
public import P.ExtensionFiniteCondition_M04222
public import P.ExistsMapOfAevalEqZeroIff_M02714
public import P.ProjectorValueLeAddDist_M30191

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.SubmoduleTransport

open Ari_102 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Sub_100 ExtendedRiemannHypothesis_1.Sub_100.Closed_1
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem indexed_pairing_lower_bound_1 (h : Ext L) {y z : h.W.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hz : admissible_field_set z) {J : Finset prime_measure_index}
    (blo_104 : uniform_number_field_property_2 J) (hzJ : supported_on_variables J z) :
    -(isi_100 (exi_148 y) * isi_100 z) ≤ matrix_family_bilinear_form ((sum_index_at h).φ y) z :=
  indexed_pairing_lower_bound h blo_104 hzJ y

end ExtendedRiemannHypothesis_1.Sub_100.SubmoduleTransport
