import P.WeightedFramePolynomials_M56032

open w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

def galois_restriction_of_bombieri_lang : Prop := bombieri_lang_conjecture_9 → galois_restriction_witness_of_composition

def auxiliary_condition_34 : Prop := bombieri_lang_condition_5 → galois_restriction_witness_of_composition → SmoothSeparatedModel

def base_condition_20 : Prop := dominating_transcendence_basis → relative_bombieri_lang_conjecture

def reduction_condition : Prop := weighted_frame_bombieri_lang_condition → bombieri_lang_conjecture_5

def comparison_condition_9 : Prop := BoxMeasureSpace → bombieri_lang_condition_7

def approximation_hypothesis : Prop := bombieri_lang_uniformity → weighted_frame_bombieri_lang_conjecture

def descent_condition_2 : Prop := PrimeFamilyEstimates → BoxMeasureSpace → binary_growth_bound_condition → bombieri_lang_condition_6 → bombieri_lang_condition_7 →
    exists_cone_specialization_preserving_nonzero

def independence_condition_1 : Prop := bombieri_lang_condition_7 → integer_parameter_of_product_ne_zero → exceptional_height_condition

def number_field_height_bound_condition : Prop := weighted_frame_bombieri_lang_conjecture → polynomial_relation_condition_1

def transfer_condition : Prop := relative_bombieri_lang_conjecture → bombieri_lang_conjecture_2 → bombieri_lang_conjecture_5 → exists_cone_specialization_preserving_nonzero →
    exceptional_height_condition → polynomial_relation_condition_1 → exists_regular_weight_log_bound → differential_measure_condition_8 → extension_degree_of_local_analytic_growth

def conclusion_condition : Prop := projective_image_criterion_nonempty → SmoothSeparatedModel → bombieri_lang_conjecture_1 → Birational_1 → local_height_control →
    extension_degree_of_local_analytic_growth → bombieri_lang_reduction

def nonvanishing_condition : Prop := projective_image_criterion_nonempty → SmoothSeparatedModel → bombieri_lang_conjecture_1 → Birational_1 → local_curve_derivative_bound_on_cone →
    extension_degree_of_local_analytic_growth → bombieri_lang_height_bound_1

def derivation_condition : Prop := bombieri_lang_conjecture_6 → bombieri_lang_condition → bombieri_lang_reduction → HyperbolicFinite_1

end w_arith.Hyperbolic_1
