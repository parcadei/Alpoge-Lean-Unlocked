import P.AevalPderivPolynomialAeval_M24923
import P.ExistsValuationAdaptedCoordinates_M66415
import P.CoreHypotheses_M83913

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

theorem arithmetic_product_of_meromorphic_continuity (s : ArithmeticProducts.ModelLiftingPrinciples) (l : EquivariantRadialContraction) (e : ArithmeticProducts.ArithmeticProductHypotheses) (b : analytic_order_by_discriminant_vanishing) (c : Genus_1.OppositeUnipotentFactorization.CoreHypotheses)
    (v : Core.ArithmeticProductHypotheses) (a : meromorphic_continuity_condition_1) : ArithmeticProductHypotheses := by
  have field_tower_derivation_property_of_uniformity := s.field_differential_condition s.bounded_height_interpolation
  have discr := s.differential_condition_2 field_tower_derivation_property_of_uniformity s.finite_coordinate_condition_8
  have lattice := s.lattice s.bounded_height_interpolation
  have leading := s.leading s.finite_coordinate_condition_8 discr
  have family := s.family s.bounded_height_interpolation
  have period_generator_1 := s.period_generator_1 l s.finite_coordinate_condition_8
  exact ⟨s.bounded_height_interpolation, field_tower_derivation_property_of_uniformity, s.finite_coordinate_condition_8, discr, lattice, s.intermediate_field_differential_condition_6 s.bounded_height_interpolation field_tower_derivation_property_of_uniformity s.finite_coordinate_condition_8 discr lattice leading,
    family, s.differential_extension_1 s.bounded_height_interpolation field_tower_derivation_property_of_uniformity s.finite_coordinate_condition_8 discr
      (s.differential_field_condition_7 s.bounded_height_interpolation field_tower_derivation_property_of_uniformity s.finite_coordinate_condition_8 discr lattice leading) family, period_generator_1,
    s.intermediate_field_differential_condition l e b s.finite_coordinate_condition_8 discr period_generator_1, c.specializes_to_endomorphism_polynomial.submodule_eq_2, c.specializes_to_endomorphism_polynomial.root, c.specializes_to_endomorphism_polynomial.core_identity_2,
    c.normalForm, c.finite_integer_condition_3, e.polynomial_count_condition, v.count_continuity, v.submodule_condition_of_data, v.dual, a⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
