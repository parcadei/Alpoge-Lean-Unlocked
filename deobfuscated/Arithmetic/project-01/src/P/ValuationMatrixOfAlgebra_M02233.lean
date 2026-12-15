import P.IntegralValuationPresentation_M93984
import P.FinrankAdjoinLeCardOfGaloisLabels_M52593
import P.AlgebraicIndependentOfAdjoinEqTop_M49785
set_option autoImplicit false

namespace ProjectiveVarieties_1.B

theorem valuation_matrix_of_algebra : ArithmeticAtlasHypotheses → homogeneous_valuation_tests_nonempty → derivation_test_integral_columns → field_tower_of_compatible_maps → derivation_sum_mem_valuation_subring := fun o =>
  degree_bound_of_mem_box_1.prime_specialization_of_uniformizer o.smooth_hypersurface_condition_1 o.finite_ring_of_reduction o.finite_field_of_ideal_conditions o.down fun _ _ _ _ _ h => IntegralValuationExtension.exists_level_compatible_map Alg_100 h

end ProjectiveVarieties_1.B
