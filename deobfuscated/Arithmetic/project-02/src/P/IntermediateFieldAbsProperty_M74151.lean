import P.PolynomialSystemBounds_M79945
import P.EffectiveSearchListPredicate_M80345
namespace w_arith.EffectiveForm_1

theorem intermediate_field_abs_property : absolute_value_extension_condition_26 := fun T C =>
  { proj := ComputablePolynomial.uniform_projection_predicate T
    reindex_coefficients := (ComputablePolynomial.indexed_compatibility_relation T).1
    pos := ComputablePolynomial.effective_algebraic_coordinate_predicate T
    neg := ComputablePolynomial.effective_form_relation T
    primitive_recursive_bound_4 := ComputablePolynomial.effective_search_list_predicate T C }

end w_arith.EffectiveForm_1
