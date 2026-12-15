import P.ValuationComparisonOfLinearForms_M96277

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def height_comparison_of_box_parametrization : Prop := polynomial_list_criterion box_parametrization_principle → small_parameter_valuation_of_matrix_subgroup

end is_admissible_matrix.subfield_descent
