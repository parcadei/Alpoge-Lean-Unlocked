import P.ExplicitBounds_M91209
import P.ModelLiftingPrinciples_M33423
import P.ModelLiftingPrinciples_M47711

namespace SmoothHypersurfaces_1

open w_arith w_arith.Hyperbolic_1

theorem explicit_bounds : ExplicitBounds_1 :=
  have i := Log_1.stable_lift_resolution_of_section_frames
  have s := Log_1.model_lifting_principles_1
  have t := dyadic_derivation_condition.model_lifting_principles_1
  ⟨t.compactness, t.intermediate_field_polynomial_law t.galois_valuation t.intermediate_valuation_2, t.evaluation, dyadic_derivation_condition.bombieri_lang_condition_holds_3,
    s.scheme_criterion_1 i.resolution i.principal i.scheme_field_condition (s.scheme_spec i.ideal_field_condition), i.local_trivialization_of_constant_fibers,
    i.analytic_measure_law, i.continuous_polynomial_condition_33, i.polynomial_condition_8, i.analytic_matrix_condition_11, i.auxiliary_condition_26, i.auxiliary_condition_2,
    i.base_condition_25, i.initial_condition_6, i.dominating_transcendence_basis_holds, dyadic_derivation_condition.number_field_valuation_condition_holds_4⟩

end SmoothHypersurfaces_1
