import P.NumberFieldCoordinateConditions_M19956

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

def finite_norm_condition_6 : Prop := ∀ c : Fin 4 → ℤ, (∀ i, c i ≠ 0) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite

def box_parametrization_principle (P : ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → K → Prop) :
    Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (la : K), ‖(2 : K)‖ = 1 / 2 → P K F D a la

def regular_derivation_fiberwise_tower_principle : Prop := box_parametrization_principle fun K F _ _ _ D a _ => RegularDerivation D → IsCurveFunctionField K F → AdmissibleScale D → ExtValProp.Com_101 D a → field_tower_principle_1 (valuation_monomial_lt_comparison a)
def residue_basis_lifts_at_two_condition : Prop := ResidueBasisLifts fun p _ F _ _ D => p = 2 → RegularDerivation D ∧ IsCurveFunctionField (PadicAlgCl p) F ∧ AdmissibleScale D
def polynomial_map_family_condition : Prop := ∀ (R : Type) [Field R] [CharZero R],
  {u : Fin 4 → ℚ | u 0 = 1 ∧ (∀ i, u i ≠ 0) ∧ field_tower_principle_1 fun i => (u i : R)}.Finite

def transcendental_curve_parameter_spec : Prop := box_parametrization_principle fun K F _ _ _ _ a _ => IsCurveFunctionField K F → Transcendental K (a 1) → Spec K (a 1)
def finite_norm_condition_1 : Prop := Over fun p _ F _ _ D => p = 2 → ∀ l (A : PolynomialReconstructionConditions l D), A.InvariantPairApproximation → RegularDerivation D →
  IsCurveFunctionField (PadicAlgCl p) F → AdmissibleScale D
def interval_quotient_of_residue_derivation_data : Prop := box_parametrization_principle fun _ _ _ _ _ D a la => AdmissibleScale D → ResidueDerivationData D a la → SubobjectIntervalQuotient D a la
def zmod_finset_condition : Prop := box_parametrization_principle fun K F _ _ _ D a ζ => ζ ^ 8 = -1 → RegularDerivation D → IsCurveFunctionField K F → AdmissibleScale D → ExtValProp.Com_101 D a →
  ∃ i la, let b := ExtValProp.pro_100 (algebraMap K F ζ) i a; let b' := fun j => b j / b 3
    ResidueDerivationData D b' la ∧ (DifferentialCoordinateSystem K b' ∨ PolynomialEliminationData K b' ∧ uniform_number_field_property_2 K b')
def One : Prop := box_parametrization_principle fun K _ _ _ _ D a la => ArithmeticScaleConditions D a la → DifferentialCoordinateSystem K a ∨ PolynomialEliminationData K a → ¬ Wro_100 K a → submodule_group_condition_8 K a
def intermediate_valuation_hypothesis_3 : Prop := box_parametrization_principle fun K F _ _ _ D a la => ArithmeticScaleConditions D a la → ∀ (v j k k' : K) (m : ℝ), 0 < m → ‖v‖ < 1 → ‖j‖ ≤ ‖v‖ →
  IntegralLieBracketBasis K (a 1) (is_term_sum a ^ 2 + algebraMap K F j * is_term_sum a - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  IntegralLieBracketBasis K (a 1) (valuation_parameter_2 a ^ 2 + algebraMap K F j * valuation_parameter_2 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  Le K (a 1) (exists_coordinate_slice_degree_lt_three D a la 0 1 - algebraMap K F k * a 0 * a 1) m → Le K (a 1) (exists_coordinate_slice_degree_lt_three D a la 2 3 - algebraMap K F k' * a 2) m →
  v ≠ 0 → ∃ c : K, Le K (a 1) (exists_coordinate_slice_degree_lt_three D a la 0 2 - algebraMap K F c * a 0 * a 2) (m / ‖v‖)
def LieFactorIsomorphism : Prop := box_parametrization_principle fun K _ _ _ _ D a la => ArithmeticScaleConditions D a la → submodule_group_condition_8 K a →
  PadicPointProximity D a la ∧ admissible_support_index K (a 1) (a 0) (a 1) (a 2) (arithmetic_function_family_of_intertwining (1 / 2))
def triple_place_condition : Prop := box_parametrization_principle fun K _ _ _ _ D a la => ArithmeticScaleConditions D a la → uniform_number_field_property_2 K a → ¬ Wro_100 K a
def GradedOperatorExpansion : Prop := box_parametrization_principle fun K _ _ _ _ D a la => ArithmeticScaleConditions D a la → PadicPointProximity D a la → SquareCornerBounds K a (arithmetic_function_family_of_intertwining (1 / 2)) →
  ∃ r < arithmetic_function_family_of_intertwining (1 / 2), SquareCornerBounds K a r
def polynomial_jet_compatibility : Prop := box_parametrization_principle fun K _ _ _ _ D a la => ArithmeticScaleConditions D a la → PadicPointProximity D a la → ∀ r < arithmetic_function_family_of_intertwining (1 / 2), SquareCornerBounds K a r →
  SquareCornerBounds K a (arithmetic_function_family_of_intertwining (7 / 4))
def ArithmeticLevelConditions : Prop := box_parametrization_principle fun K _ _ _ _ D a la => ArithmeticScaleConditions D a la → PadicPointProximity D a la → SquareCornerBounds K a (arithmetic_function_family_of_intertwining (7 / 4)) → field_tower_principle_1 (valuation_monomial_lt_comparison a)

def finite_norm_condition_9 : Prop := transcendental_curve_parameter_spec → rooted_direction_system_existence → LevelSeven_1.intermediate_field_valuation_extension_condition → finite_norm_condition_1
def finite_height_condition : Prop := padic_approximate_log_existence → ProjectiveImageCriterion → valuation_hypothesis_1 → invariant_pair_prime_valuation_condition → prime_valuation_bound_1 → finite_norm_condition_1 → residue_basis_lifts_at_two_condition
def residue_set_of_interpolation_and_comparison : Prop := ExtValProp.Bou_100 → ExtValProp.Choice → ExtValProp.pol_101 → ExtValProp.wronskian_product_span_inclusion → ExtValProp.relation_action_and_interpolation_estimate → ExtValProp.GeneratedSublatticeEmbedding → zmod_finset_condition
def valuation_estimate_condition : Prop := intermediate_valuation_hypothesis_3 → LieFactorIsomorphism
def field_parameter_condition : Prop := intermediate_valuation_hypothesis_3 → triple_place_condition
def level_seven_condition : Prop := transcendental_curve_parameter_spec → interval_quotient_of_residue_derivation_data → zmod_finset_condition → One → LieFactorIsomorphism → triple_place_condition → GradedOperatorExpansion → polynomial_jet_compatibility → ArithmeticLevelConditions → regular_derivation_fiberwise_tower_principle
def finite_norm_bound_10 : Prop := FixedPairDecomposition → residue_basis_lifts_at_two_condition → ExtValProp.wronskian_product_span_inclusion → ExtValProp.valuation_extension_condition_4 → regular_derivation_fiberwise_tower_principle → polynomial_map_family_condition → finite_norm_condition_6

theorem valuation_extension_of_local_bounds (r : ExtValProp.Bou_100) (c : ExtValProp.Choice) (t : ExtValProp.pol_101) (w : ExtValProp.wronskian_product_span_inclusion) (p : ExtValProp.relation_action_and_interpolation_estimate)
    (y : ExtValProp.GeneratedSublatticeEmbedding) (h1 : transcendental_curve_parameter_spec) (h2 : interval_quotient_of_residue_derivation_data) (h3 : residue_set_of_interpolation_and_comparison) (h4 : One) (h5 : intermediate_valuation_hypothesis_3) (abv_100 : valuation_estimate_condition)
    (h7 : field_parameter_condition) (h_loc_9582 : GradedOperatorExpansion) (h_loc_102 : polynomial_jet_compatibility) (hlo_156 : ArithmeticLevelConditions) (h_loc_5274 : level_seven_condition) : regular_derivation_fiberwise_tower_principle :=
  h_loc_5274 h1 h2 (h3 r c t w p y) h4 (abv_100 h5) (h7 h5) h_loc_9582 h_loc_102 hlo_156

end w_arith.ValueGroupArithmetic
