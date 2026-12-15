import P.CoreDimensionBound_M70493
import P.ProjectiveTorusDependence_M09820

namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1.RealPolynomialCoordinates

theorem polynomial_bound_spec : degree_growth_condition_4 core_dimension_bound := fun g => ⟨by
  unfold core_dimension_bound
  positivity, fun _ h _ _ => exists_smul_theta_value h two_ne_zero even_two⟩

end NumberFieldEmbeddings_1
