import P.ModelLiftingPrinciples_M48078
import P.PlaneGenusIffIntermediateFieldEquation_M01366
import P.PolynomialBoundOfHeightOne_M50844
import P.ModelLiftingPrinciples_M94525
import P.ValuedFieldTransfer_M16710
import P.FiniteBoundedIntMvPolynomials_M76511
import P.TransferInvariantValuationPredicate_M59726
import P.Closed_M25736

namespace w_arith.ValuedFieldExtensions_5.SmoothCenterResolutionWithNormalizedGap

open SmoothCurve_1

theorem ideal_bound_condition_holds : ideal_bound_condition_2 := ideal_bound_of_theta_bound ExtensionMatrices.uniform_bound_of_galois_measure.2.1

theorem polynomial_bound_of_height_one (g : ℕ) (h : 2 ≤ g) : sharp_mordell_conjecture_for_genus g := effective_growth_ack_add_five.polynomial_bound_of_height_one h

theorem scheme_absolute_value_data : Scheme.Ari_101 :=
  have a := integral_matrix_field_laws.valuation_growth_of_auxiliary_bounds (model_lifting_principles_1.before unipotent_cell_hypotheses)
  have b := witt_homogeneous_certificate.core_data_of_valuation_growth prime_block_hypotheses a PolynomialLinearAlgebra_1.DenseRationalPlaceSystem.absolute_value_bound_holds_3
  have s := witt_homogeneous_certificate.model_lifting_principles_1
  ⟨a.words', a.specialization_of_aeval_relations, a.sections', a.valuation_geometry, a.geometric_valuation_condition_3, a.dedekind_domain_data_1, b.integral_subfield_condition, b.number_field_condition_8,
    prime_block_hypotheses.absolute_value_of_box_space a b.local_trivialization_of_constant_fibers, b.powers, b.valuation_condition_8, a.finite_index_condition_42, a.valuation_submodule_condition_4, a.dedekind_condition_7,
    a.algebra_condition_7, a.number_field_ideal_data, s.auxiliary_bound_3 b, s.intermediate_integrality_3 b, s.comparison_condition_4 b (s.structural_condition_5 b), s.base_condition_26 b⟩

theorem exists_marked_curve_family : SlopeComparisonHypotheses ∧ witt_homogeneous_certificate.exists_derivation_intertwining_aeval ∧ witt_homogeneous_certificate.polynomial_map_family_condition ∧ witt_homogeneous_certificate.linear_system_solution_quot_size_bound ∧ witt_homogeneous_certificate.number_field_height_condition :=
  have a := model_lifting_principles_1.before unipotent_cell_hypotheses
  have b := witt_homogeneous_certificate.core_data_of_valuation_growth prime_block_hypotheses (integral_matrix_field_laws.valuation_growth_of_auxiliary_bounds a) PolynomialLinearAlgebra_1.DenseRationalPlaceSystem.absolute_value_bound_holds_3
  have s := witt_homogeneous_certificate.model_lifting_principles_1
  ⟨a, s.structural_condition_5 b, s.auxiliary_bound_3 b, s.intermediate_integrality_3 b, s.base_compatibility b⟩

theorem change : curve_base_change_condition := sharp_mordell_conjecture_holds_3

end w_arith.ValuedFieldExtensions_5.SmoothCenterResolutionWithNormalizedGap
