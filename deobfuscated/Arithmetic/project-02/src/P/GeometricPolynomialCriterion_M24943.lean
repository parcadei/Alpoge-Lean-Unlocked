import P.ExistsClosedLocusPolynomial_M20374
import P.SubsetOfFieldValuedPoints_M70943

namespace AbelianSetting_1

theorem geometric_polynomial_criterion : analytic_derivative_bound := fun _ _ _ c =>
  ⟨fun q m hq => analytic_derivative_bound.exists_closed_locus_polynomial c q m hq, fun _ _ hY int_109 h => analytic_derivative_bound.subset_of_field_valued_points hY int_109 h⟩

end AbelianSetting_1
