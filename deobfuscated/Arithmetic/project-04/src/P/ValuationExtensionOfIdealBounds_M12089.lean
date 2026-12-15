import P.IntermediateFieldContinuityCondition_M58522
import P.ExistsUniversalSupportPolynomial_M69354
set_option autoImplicit false

theorem UniformPoints_1.ValuedPolynomialExtension_1.W.valuation_extension_of_ideal_bounds : UniformPoints_1.W.intermediate_field_continuity_condition := fun h_arg_4023 =>
  ⟨fun σ => IntegralPolynomialRelations_3.U 9 (UniformPoints_1.ValuedPolynomialExtension_1.W.hom_100 σ), UniformPoints_1.ValuedPolynomialExtension_1.W.vanishing_bound_le_of_approx, fun _ _ _ _ _ u _ l _ c => UniformPoints_1.ValuedPolynomialExtension_1.W.exists_prime_vanishing_ideal_1 h_arg_4023 u l c⟩
