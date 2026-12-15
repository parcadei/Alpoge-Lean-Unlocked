import Mathlib
import P.FderivBlockComponent_M67622
import P.MemRootOfNonzeroWeight_M13317
import P.RootSpaceBracketNeZero_M67977

set_option autoImplicit false
namespace finite_scale_index.valuation_matrix_subring

theorem analytic_derivative_condition_holds_4 : dot_product_vanishing_of_local_star :=
  finite_condition_of_rational_algebra_data
    (by intro L _ _ _ _ H _; exact exists_root_vector_family H)
    (by intro L _ _ _ _ H _ h h3 hinj α β hα; exact chain_length_le_two h h3 hinj α β hα)

end finite_scale_index.valuation_matrix_subring
