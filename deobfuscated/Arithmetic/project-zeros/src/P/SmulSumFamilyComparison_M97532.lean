module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

open Classical

variable {w : com_125.FlatUltrafilterModel}

theorem smul_sum_family_comparison {Γ : Type} [Fintype Γ] (c a b a' b' : ℝ≥0) (ha : c * a = a') (hb : c * b = b')
    (z : Inv_100 w Γ) :
    SquareCornerBounds (Inv_100.smul c (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 a) (Inv_100.smul b z))) (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 a') (Inv_100.smul b' z)) 0 := by
  intro X _
  subst ha hb
  simp only [Inv_100.smul, FiniteIndexData.add, Inv_100.combine_siegel_families, Inv_100.differential_height_data_of_coordinates_2]
  rw [MetricCone.smul_metric_cone_box, smul_smul, smul_smul, dist_self]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1
