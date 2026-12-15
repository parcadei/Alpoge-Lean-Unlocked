import P.ModelLiftingPrinciples_M89399
import P.SchemeSettingOfHeightBounds_M74846
import P.MordellBoundOfLe_M79700
import P.ModelLiftingPrinciples_M28157

namespace w_arith.PolynomialLinearAlgebra_1
open Genus_1.OppositeUnipotentFactorization (eli_100)

theorem Field.exists_filtered_section_of_degree_zero : Field.SchemeSetting_1 :=
  Field.scheme_setting_of_height_bounds (Field.model_lifting_principles_1.top eli_100 DenseRationalPlaceSystem.absolute_value_condition_6).1 (PolynomialHeights_1.model_lifting_principles_1.finite_index_bound_5 eli_100)
    (PolynomialHeights_1.model_lifting_principles_1.iterated_derivative_bound_of_abelian_condition eli_100 (PolynomialHeights_1.model_lifting_principles_1.finite_index_bound_5 eli_100))

theorem mordell_finset_bound (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    height_approximation_condition_2 g s (1 / (s + 1)) (mordell_bound_1 22 s + 4 * s + 2 * s * ((4 * g + 2) ^ 4).factorial) :=
  (Field.model_lifting_principles_1.top eli_100 DenseRationalPlaceSystem.absolute_value_condition_6).2 Field.exists_filtered_section_of_degree_zero g s _ _ pos (by positivity)
    (div_le_one_of_le₀ (by linarith [s.cast_nonneg (α := ℝ)]) (by positivity)) (mordell_bound_of_le s g pos le)

end w_arith.PolynomialLinearAlgebra_1
