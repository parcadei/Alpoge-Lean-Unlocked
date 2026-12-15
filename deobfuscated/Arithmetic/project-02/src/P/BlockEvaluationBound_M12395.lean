import P.ReconstructionHypothesis_M49162

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

theorem block_evaluation_bound (h1 : has_homogeneous_equations) (h2 : has_rational_specialization) (h3 : number_field_polynomial_height_condition_1) (h4 : dedekind_weight_of_arithmetic_subgroup) (h5 : reconstruction_hypothesis) (p : AbsoluteValueExtensionLaws)
    (m : SpectralCoordinateHypotheses) (f : DifferentialExactnessHypotheses) (c : Core) (d : ideal_bound_condition_2) :
    (is_arithmetic_subgroup → dedekind_weight_condition_2) ∧ (approximation_bound_of_polynomial_direction → polynomial_height_condition_9) :=
  have local_congruence_of_intertwining := h3 (h2 p m.split (h1 d)) m.frobenius_lift_approximation m.coords
  ⟨h4 p local_congruence_of_intertwining f c, h5 p local_congruence_of_intertwining f c⟩

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
