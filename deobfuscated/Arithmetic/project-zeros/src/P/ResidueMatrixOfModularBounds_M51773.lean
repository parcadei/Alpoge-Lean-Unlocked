module

public import P.PrimeResidueOfMatrixBounds_M07298
public import P.ResidueRingMatrixBound_M02025

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
open ExtendedRiemannHypothesis_1.PrimeReduction_3

theorem residue_matrix_of_modular_bounds (h_arg_1706 : local_residue_of_independence) (gram : residue_matrix_bound_2) (sub : residue_matrix_relation) (h_arg_9615 : residue_ring_matrix_condition_1)
    (witt_weight_bound_teichmuller : teichmuller_diagonal_identity_1) (h_arg_12650 : modular_matrix_condition_2) (one : residue_ring_matrix_bound) : residue_matrix_condition_5 :=
  fun lim => one lim h_arg_1706 sub gram h_arg_9615 witt_weight_bound_teichmuller h_arg_12650

theorem modular_compatibility_of_rank (h_arg_1706 : local_residue_of_independence) (gram : residue_matrix_bound_2) (sub : residue_matrix_relation) (normal : arithmetic_elimination_condition_1) (h_arg_9615 : residue_ring_matrix_condition_1)
    (witt_weight_bound_teichmuller : teichmuller_diagonal_identity_1) (h_arg_12650 : modular_matrix_condition_2) (one : residue_ring_matrix_bound) (unit : residue_matrix_condition_2)
    (h_arg_8899 : residue_matrix_condition_7) (finite_polynomial_system_estimate : row_add_invariance_criterion) : modular_compatibility :=
  modular_compatibility_of_matrix h_arg_1706 gram sub normal h_arg_9615 witt_weight_bound_teichmuller
    (residue_matrix_of_modular_bounds h_arg_1706 gram sub h_arg_9615 witt_weight_bound_teichmuller h_arg_12650 one) unit h_arg_8899 finite_polynomial_system_estimate

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100
