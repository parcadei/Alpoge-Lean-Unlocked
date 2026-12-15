import P.GaloisEquivariantPlaneData_M80287
import P.ReducePrimePowMul_M69557

namespace w_arith.UniformTestBounds

structure TestHypotheses : Prop

structure MomentTestBounds : Prop extends TestHypotheses where
  exists_nonsingular_derivative_matrix : UniformTestBounds.NormalizedMomentBounds

structure DifferentialTestBounds : Prop extends MomentTestBounds where
  sum_place_terms_sub_one_le : UniformTestBounds.analytic_regularity_condition_8

structure FiniteValuationTests : Prop extends DifferentialTestBounds where
  hypersurface_valuation_condition_4 : UniformTestBounds.valuation_subring_finite_subcover

structure ValuationIndependenceTests : Prop extends FiniteValuationTests where
  exists_homogeneous_tensor_poly : UniformTestBounds.valued_extension_condition_12

structure FiniteAlgebraTests : Prop extends ValuationIndependenceTests where
  coordinate_fiber : UniformTestBounds.valuation_base_change_condition_1

structure IntegralZeroSetTransfer : Prop extends FiniteAlgebraTests where
  eventually_transfer_to_alg_closed_fields : UniformTestBounds.IntegralZeroSetBounds

structure GeneratedSubspaceBounds : Prop extends IntegralZeroSetTransfer where
  basic : UniformTestBounds.GeneratedSubspace

structure UniformClosureHypotheses : Prop extends GeneratedSubspaceBounds where
  closure : UniformTestBounds.field_extension_type

structure FramedTestData : Prop extends UniformClosureHypotheses where
  frame : UniformTestBounds.Frame

structure UniformLatticeHypotheses : Prop extends FramedTestData where
  lattice : UniformTestBounds.submodule_fg_of_finite_dimensional_containment

structure IntermediateFieldDerivation : Prop extends UniformLatticeHypotheses where
  derive : UniformTestBounds.ideal_bound_condition_2

structure IntegralValuationTests : Prop extends IntermediateFieldDerivation where
  integral_valuation_test : UniformTestBounds.valuation_approximation_condition

structure UniformValuationTests : Prop extends IntegralValuationTests where
  uniform_test_bound : UniformTestBounds.valued_field_condition_1

structure ValuationLocality : Prop extends UniformValuationTests where
  locality : UniformTestBounds.valuation_product_condition_1

structure ConnectedPolynomialTests : Prop extends ValuationLocality where
  connected : UniformTestBounds.presentation_parameter_condition

structure PrimeSectionTests : Prop extends ConnectedPolynomialTests where
  sections : UniformTestBounds.affine_chart_data

structure DedekindTestBounds : Prop extends PrimeSectionTests where
  transcendental_place_condition : UniformTestBounds.number_ring_ideal_condition_1

structure ExactBlockTests : Prop extends DedekindTestBounds where
  exact : UniformTestBounds.BlockNormalForm

structure LiftedTestData : Prop extends ExactBlockTests where
  lift : UniformTestBounds.Lift

structure UniformFinitenessHypotheses : Prop extends LiftedTestData where
  finite : UniformTestBounds.residue_specialization_compatible

structure PolynomialEncodingHypotheses : Prop extends UniformFinitenessHypotheses where
  exists_theta_mem_mul_with_smul_identity : UniformTestBounds.matrix_row_condition

structure ValuedJoinHypotheses : Prop extends PolynomialEncodingHypotheses where
  join : UniformTestBounds.siegel_family_valued_extension_condition

structure IntermediateValuationHypotheses : Prop extends ValuedJoinHypotheses where
  intermediate_field_valuation_condition_55 : UniformTestBounds.intermediate_field_valuation_condition_39

structure IntermediateFieldTestBounds : Prop extends IntermediateValuationHypotheses where
  contract : UniformTestBounds.valued_extension_condition_2

structure UniformPolynomialTestHypotheses : Prop extends IntermediateFieldTestBounds where
  homogeneous_zero_of_linear_tests : UniformTestBounds.BoundedCurveFrames

structure EquivariantPlaneTests : Prop extends UniformPolynomialTestHypotheses where
  energy_gap_le_perturbed_norm_sq : UniformTestBounds.GaloisEquivariantPlaneData

structure AffineRatioCoverBounds : Prop extends EquivariantPlaneTests where
  exists_curve_derivation_bound : UniformTestBounds.AffineRatioCover

structure ResidueSeparation : Prop extends AffineRatioCoverBounds where
  nonproportional_of_distinct_unit_residues : UniformTestBounds.uniform_number_field_property_2

structure UniformGenerationHypotheses : Prop extends ResidueSeparation where
  generate : UniformTestBounds.Generate_1

structure FiniteNumberFieldTestBounds : Prop extends UniformGenerationHypotheses where
  number_field_valuation_spec_1 : UniformTestBounds.prime_cardinality_condition

structure CanonicalMatrixTests : Prop extends FiniteNumberFieldTestBounds where
  canonical : UniformTestBounds.exponential_integrability_flag_lifting

structure FieldAlgebraTests : Prop extends CanonicalMatrixTests where
  field_algebra_test : UniformTestBounds.valuation_specialization_condition_22

structure NumberFieldTests : Prop extends FieldAlgebraTests where
  valuation_condition_of_derivation_atlas : UniformTestBounds.number_field_valuation_hypothesis_5

end w_arith.UniformTestBounds
