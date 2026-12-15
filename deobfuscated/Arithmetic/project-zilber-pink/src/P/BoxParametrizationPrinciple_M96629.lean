import P.ParameterIdentities_M61594
import P.SplitInvariantFrameMono_M93253

set_option autoImplicit false
namespace finite_scale_index.rational_subspace_weight_condition
def valuative_matrix_condition_2 : Prop := Nonempty DerivationEmbeddingInvariance
def box_parametrization_principle : Prop := (∀ S, integral_matrix_polynomial_bound.even_theta_integrality S) ∧ (∀ S, integral_matrix_polynomial_bound.even_theta_ideal_condition_1 S) ∧ (∀ S, integral_matrix_polynomial_bound.theta_integrality_condition S) ∧ (∀ S, indexed_polynomial_row.number_field_valuation_property S)
end finite_scale_index.rational_subspace_weight_condition
