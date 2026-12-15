import P.HomogeneousBoundProdPow_M07551
import P.EventuallyAndOfFieldExtensions_M02356

set_option autoImplicit false

namespace differentiable_function_integral_estimate.G
open is_admissible_matrix

theorem valuative_field_condition_of_matrix_bounds (al : indexed_infinite_place_condition 9) (sz : ∀ g M r 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲) R, Ari_100 9 g M → rep_top_eq_smul g r M R →
    D.BoundedCoefficientFamily (theta_coordinate_value_pow_four_transform g r) (PolynomialMatrix_4.E 9 R)) : valuative_field_condition_2 := fun g M l =>
  ⟨l.indexed_integral_expression, l.mono (by norm_num) le_rfl, fun r 𝔲 D => ⟨(al g M l r 𝔲 D).1, fun R h => sz g M r 𝔲 D R l h⟩⟩

end differentiable_function_integral_estimate.G
