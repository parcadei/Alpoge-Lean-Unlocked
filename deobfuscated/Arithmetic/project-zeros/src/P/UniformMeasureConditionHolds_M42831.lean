module

public import P.MulLePowOfAddLe_M00410
public import P.GaloisFieldMeasure_M55327
public import P.GaloisEntropyOfResidueMeasure_M80924
public import P.FiniteEntropyOfFilterCondition_M26647
public import P.RationalBoxApproximationCongr_M44983
public import P.PairStepOfLoc_M33217
public import P.ComputableFilter_M32589
public import P.ResidueMeasureOfGalois_M86618

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1

theorem uniform_measure_condition_holds : uniform_measure_condition :=
  FiniteEntropy_1.log_bound_of_finite_estimates galois_field_measure
    (CutOutInWeight_1.relation_action_and_interpolation_estimate.galois_entropy_of_residue_measure galois_field_measure (SignedPairingIdentities.residue_measure_of_galois (Filter.filter' galois_field_measure) galois_field_measure))
    (matrix_sequence_bound_1.finite_family_of_galois_bounds galois_field_measure (ScaledFiltrationCompatibility.pair_step_of_loc galois_field_measure))
    (CutOutInWeight_1.LatticeSpanningWitness.finite_entropy_of_filter_condition galois_field_measure (SignedPairingIdentities.residue_measure_of_galois (Filter.filter' galois_field_measure) galois_field_measure)
      (Filter.filter' galois_field_measure))

end ExtendedRiemannHypothesis_1
