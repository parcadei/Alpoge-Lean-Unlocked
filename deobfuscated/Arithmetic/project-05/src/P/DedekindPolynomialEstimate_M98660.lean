module

public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

namespace Corollaries_1

open Polynomial

theorem dedekind_polynomial_estimate : auxiliary_poly_separable_and_degree := fun J =>
  ⟨separable_prod_X_sub_C_iff'.2 fun _ _ _ _ h => Nat.cast_injective h, by
    rw [rational_auxiliary_polynomial_1, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]⟩

end Corollaries_1
