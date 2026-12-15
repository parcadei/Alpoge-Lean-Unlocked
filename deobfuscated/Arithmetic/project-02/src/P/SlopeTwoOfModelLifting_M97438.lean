import P.BoundOfModelLifting_M10077
import P.LogBoundLePow_M59490
import P.ArithmeticMatrixConditionHolds_M88227
import P.ExistsMapOfProjectiveRelations_M49024
import P.IdealEstimateLinearIndependence_M28107
import P.NumberFieldIndependenceConditionHolds_M24622
import P.LinearIndependenceHolds_M32013

namespace w_arith.Flat
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem nat_bound_of_height_and_frame (ring : dedekind_ideal_condition_4) (abelian_height_galois_bound : dedekind_specialization_condition_2) (frame : exists_bounded_divisible_integral_family) : natural_number_condition :=
  bound_of_model_lifting ring abelian_height_galois_bound frame
    (ring_of_integers_estimate linear_independence_norm_bound_2 submodule_independence_bound linear_independence_norm_bound integer_matrix_estimate) arithmetic_matrix_condition_holds_1
    Bounded_1.exists_map_of_projective_relations Bounded_1.model_lifting_principles_1

theorem slope_two_of_model_lifting (curve_equation_bounds : natural_number_condition) (h : ConductorRingHypotheses) (s : LieFactorIsomorphism.ModelLiftingPrinciples) :
    SlopeTwoWith_1 LieFactorIsomorphism.diagonal_quadratic_sequence_bound (AllDegreesForm_1.LieFactorIsomorphism.polynomial_height_bound_2 2) ∧ SlopeTwoExplicit_1 :=
  have named := LieFactorIsomorphism.slope_two_of_quadratic_reindexing h s number_field_independence_condition_holds ideal_estimate_linear_independence linear_independence_holds (B := growth_sequence 2) (by decide)
    fun a ha => curve_equation_bounds 2 a two_pos ha
  ⟨named, LieFactorIsomorphism.explicit_slope_two_of_slope_two named⟩

end w_arith.Flat
