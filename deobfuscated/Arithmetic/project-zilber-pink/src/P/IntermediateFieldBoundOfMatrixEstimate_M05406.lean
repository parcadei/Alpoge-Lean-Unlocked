import P.RankOptionCoordinates_M55269
import P.PolynomialExtensionOfNondegenerate_M80299
import P.ExistsFractionOfAdjoinEq_M35005
import P.PowMulMemOfSpanMulLe_M72002

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem module_condition_of_analytic_continuation (h5 : analytic_continuity_condition_1) (h_loc_102 : annihilator_analytic_extension_condition) : annihilator_analytic_continuation_condition := modular_condition_of_analytic_extension h5 h_loc_102
theorem intermediate_field_bound_of_matrix_estimates (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (a : differential_coordinate_value) (p : analytic_coordinate_differentiability_condition) (s : analytic_chart_derivative_condition) : tripotent_analytic_subfield_condition :=
  analytic_subfield_of_small_coordinates G l k b a.admissible_analytic_derivative p (local_sections_eq_near_of_eq G l k b s)
theorem analytic_extension_implications : (analytic_continuity_condition_1 → annihilator_analytic_extension_condition → annihilator_analytic_continuation_condition) ∧ (coefficientNorm_1 → block_coordinate_linearity_and_recovery → exists_action_period_matrix_bound → analytic_continuity_condition_1 → annihilator_analytic_continuation → SL → stabilizer_index_and_conjugate_bounds) ∧
    ∀ (_ : ValuationGrowthHypotheses) (_ : ComplexMatrixIdentities) (_ : AdmissibleMatrixHypotheses) (_ : ComplexMatrixHypotheses), analytic_coordinate_differentiability_condition ∧ valuation_extension_assumption ∧ analytic_coordinate_field_condition ∧ (differential_coordinate_value → analytic_chart_derivative_condition → tripotent_analytic_subfield_condition ∧ (theta_locus_cardinality_criterion → analytic_differentiability_condition_3)) :=
  ⟨modular_condition_of_analytic_extension, polynomial_extension_of_nondegenerate, fun G l k b => ⟨analytic_condition_of_matrix_hypotheses G k b, valuation_extension_of_matrix_hypotheses G l k b, analytic_bound_of_valuation_extension G l b (analytic_condition_of_matrix_hypotheses G k b) (valuation_extension_of_matrix_hypotheses G l k b),
    fun a s => ⟨intermediate_field_bound_of_matrix_estimates G l k b a (analytic_condition_of_matrix_hypotheses G k b) s, algebraic_independence_of_dense_image G l k b (analytic_condition_of_matrix_hypotheses G k b) (intermediate_field_bound_of_matrix_estimates G l k b a (analytic_condition_of_matrix_hypotheses G k b) s)⟩⟩⟩
end is_admissible_matrix
