import P.AssembleCoefficientData_M90647
import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ExistsFiniteFormFamily_M29002

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.DominatesAckermann

theorem prime_indices_of_iteration {F : ℕ → ℕ} (g : PolynomialMethods.GradedFractionGenerators F) (o : finite_scale_index.valuation_matrix_subring.coefficient_data_finite_prime_condition) : PolynomialMethods.M.coefficient_data_finite_prime_condition (PolynomialMethods.mem_succ_of_bounded_iteration F) := fun D R s =>
  PolynomialMethods.growth_subalgebra.exists_bounded_circuit_and_coordinate_model o D s.1 s.2.1.1 ((g.image_mem_of_dual_frames (R := R) (j := 1)).trans (g.homogeneous_relation_matrix (R := R) 1))

end finite_scale_index.valuation_matrix_subring.DominatesAckermann
