import P.AffineRatioCoverBounds_M31453
import P.PolynomialAtlasHypotheses_M10968

namespace w_arith.UniformTestBounds

structure ProjectivePolynomialTests : Prop extends NumberFieldTests where
  projective : UniformTestBounds.number_field_valuation_condition_1

structure FiniteSetTestBounds : Prop extends ProjectivePolynomialTests where
  affine_chart_to_sections : UniformTestBounds.chart_index_type

structure FiniteIndexTests : Prop extends FiniteSetTestBounds where
  finite_index_test : UniformTestBounds.reconstruction_space_nonempty

structure NumberFieldValuationTests : Prop extends FiniteIndexTests where
  number_field_valuation_test : UniformTestBounds.reconstruction_geometrically_connected

structure FieldTestHypotheses : Prop extends NumberFieldValuationTests where
  field_test : UniformTestBounds.number_field_valuation_restriction

structure IdealSheafTests : Prop extends FieldTestHypotheses where
  scheme_ideal_test : UniformTestBounds.number_field_valuation_normalization

structure FiniteCoordinateTests : Prop extends IdealSheafTests where
  finite_index_bound_20 : UniformTestBounds.reconstruction_bounded_integral_frame

structure ValuedExtensionTests : Prop extends FiniteCoordinateTests where
  valued_field_test : UniformTestBounds.reconstruction_pullback_with_nonunit_locus

structure UniformEndpointHypotheses : Prop extends ValuedExtensionTests where
  polynomial_bound_of_height_one : UniformTestBounds.endpoint_order_condition

structure ValuationSpecialization : Prop extends UniformEndpointHypotheses where
  specialise_1 : UniformTestBounds.local_dedekind_condition

structure GaloisReductionHypotheses : Prop extends ValuationSpecialization where
  reduce : UniformTestBounds.integer_polynomial_pair_condition

structure TangentDimensionTests : Prop extends GaloisReductionHypotheses where
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : UniformTestBounds.DifferentialCoordinateSystem

structure ArithmeticDescentHypotheses : Prop extends TangentDimensionTests where
  descend : UniformTestBounds.homogeneous_test_restricted_valuation_condition

end w_arith.UniformTestBounds
