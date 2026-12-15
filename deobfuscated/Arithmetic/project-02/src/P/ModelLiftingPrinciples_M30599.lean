import P.SignedPairingIdentities_M66533

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance

def witt_coordinate_ring_condition_1 : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility

def abstract_condition : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility → ArithmeticCoordinateBounds

def abstract_hypothesis : Prop := ArithmeticProductHypotheses → polynomial_jet_compatibility

def abstract_criterion : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility → pairing_absolute_value_hypothesis

def effective_bound_condition_4 : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility → pairing_absolute_value_hypothesis → exists_integral_gap_model_with_scale

def abstract_property : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility → ArithmeticCoordinateBounds → pairing_absolute_value_hypothesis → exists_integral_gap_model_with_scale → exists_divisor_with_noncoprime_reduction

def geometric_growth_condition : Prop := ArithmeticProductHypotheses → polynomial_jet_compatibility → differential_generic_point_equations

def index_block_hypothesis : Prop := ArithmeticProductHypotheses → HeightTransfer_1

def genus_bound_condition_1 : Prop := ArithmeticProductHypotheses → differential_generic_point_equations → cyclic_divisor_coordinate_equations

def abstract_assertion : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility → polynomial_pair_decomposition_condition

def abstract_premise : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility → polynomial_jet_compatibility → pairing_absolute_value_hypothesis → HeightTransfer_1 → polynomial_system_unique_triple

def phase_action_mv_polynomial_hypothesis : Prop := ArithmeticProductHypotheses → pairing_absolute_value_hypothesis → cyclic_divisor_coordinate_equations → polynomial_pair_decomposition_condition → polynomial_system_unique_triple → polynomial_system_property

def abstract_statement : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility → pairing_absolute_value_hypothesis → SignedPairingIdentities

def tangent_condition : Prop := ArithmeticProductHypotheses → pairing_absolute_value_hypothesis → SignedPairingIdentities → radial_contraction_system_principle

def uniform_growth_condition : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility → pairing_absolute_value_hypothesis → SignedPairingIdentities → place_weight_condition_2

def abstract_assumption : Prop := ArithmeticProductHypotheses → ResidueMetricCompatibility → pairing_absolute_value_hypothesis → height_transfer_condition

def valuation_derivation_of_height_transfer : Prop := ArithmeticProductHypotheses → pairing_absolute_value_hypothesis → SignedPairingIdentities → place_weight_condition_2 → height_transfer_condition → valuation_derivation_condition_2

def differential_valuation_of_signed_pairings : Prop := ArithmeticProductHypotheses → pairing_absolute_value_hypothesis → SignedPairingIdentities → differential_valuation_condition_1

def abstract_requirement : Prop := ArithmeticProductHypotheses → valuation_derivation_condition

structure ModelLiftingPrinciples : Prop where
  finite_valuation_data : witt_coordinate_ring_condition_1
  auxiliary_condition_16 : abstract_condition
  linear : abstract_hypothesis
  admissibility_condition_2 : abstract_criterion
  initial_condition_2 : effective_bound_condition_4
  base_hypothesis_2 : abstract_property
  polynomial_of_jet_compatibility : geometric_growth_condition
  transfer : index_block_hypothesis
  polynomial_reduction : genus_bound_condition_1
  polynomial_of_finite_data : abstract_assertion
  polynomial_of_height_transfer : abstract_premise
  exists_universal_chart_overlap : phase_action_mv_polynomial_hypothesis
  table : abstract_statement
  abs_val_of_signed_pairing : tangent_condition
  field_of_signed_pairing : uniform_growth_condition
  abs_val_of_ring_condition : abstract_assumption
  compatibility_hypothesis_5 : valuation_derivation_of_height_transfer
  structural_hypothesis_12 : differential_valuation_of_signed_pairings
  valuation_differential_of_coordinates : abstract_requirement
  valuation_differential_condition_6 : differential_valuation_bound_2

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples)
    (finite_condition_of_radial_contraction : ArithmeticProductHypotheses) : IntegralDerivationHypotheses := by
  have finite_valuation_data : ResidueMetricCompatibility := s.finite_valuation_data finite_condition_of_radial_contraction
  have auxiliary_condition_16 : ArithmeticCoordinateBounds := s.auxiliary_condition_16 finite_condition_of_radial_contraction finite_valuation_data
  have linear : polynomial_jet_compatibility := s.linear finite_condition_of_radial_contraction
  have admissibility_condition_2 : pairing_absolute_value_hypothesis := s.admissibility_condition_2 finite_condition_of_radial_contraction finite_valuation_data
  have initial_condition_2 : exists_integral_gap_model_with_scale := s.initial_condition_2 finite_condition_of_radial_contraction finite_valuation_data admissibility_condition_2
  have base_hypothesis_2 : exists_divisor_with_noncoprime_reduction := s.base_hypothesis_2
    finite_condition_of_radial_contraction finite_valuation_data auxiliary_condition_16 admissibility_condition_2 initial_condition_2
  have polynomial_of_jet_compatibility : differential_generic_point_equations := s.polynomial_of_jet_compatibility finite_condition_of_radial_contraction linear
  have transfer : HeightTransfer_1 := s.transfer finite_condition_of_radial_contraction
  have polynomial_reduction : cyclic_divisor_coordinate_equations := s.polynomial_reduction finite_condition_of_radial_contraction polynomial_of_jet_compatibility
  have polynomial_of_finite_data : polynomial_pair_decomposition_condition := s.polynomial_of_finite_data finite_condition_of_radial_contraction finite_valuation_data
  have polynomial_of_height_transfer : polynomial_system_unique_triple := s.polynomial_of_height_transfer
    finite_condition_of_radial_contraction finite_valuation_data linear admissibility_condition_2 transfer
  have exists_universal_chart_overlap : polynomial_system_property := s.exists_universal_chart_overlap
    finite_condition_of_radial_contraction admissibility_condition_2 polynomial_reduction polynomial_of_finite_data polynomial_of_height_transfer
  have table : SignedPairingIdentities := s.table finite_condition_of_radial_contraction finite_valuation_data admissibility_condition_2
  have abs_val_of_signed_pairing : radial_contraction_system_principle := s.abs_val_of_signed_pairing finite_condition_of_radial_contraction admissibility_condition_2 table
  have field_of_signed_pairing : place_weight_condition_2 := s.field_of_signed_pairing
    finite_condition_of_radial_contraction finite_valuation_data admissibility_condition_2 table
  have abs_val_of_ring_condition : height_transfer_condition := s.abs_val_of_ring_condition finite_condition_of_radial_contraction finite_valuation_data admissibility_condition_2
  have compatibility_hypothesis_5 : valuation_derivation_condition_2 := s.compatibility_hypothesis_5
    finite_condition_of_radial_contraction admissibility_condition_2 table field_of_signed_pairing abs_val_of_ring_condition
  have structural_hypothesis_12 : differential_valuation_condition_1 := s.structural_hypothesis_12 finite_condition_of_radial_contraction admissibility_condition_2 table
  have valuation_differential_of_coordinates : valuation_derivation_condition := s.valuation_differential_of_coordinates finite_condition_of_radial_contraction
  have valuation_differential_condition_6 : differential_valuation_bound_2 := s.valuation_differential_condition_6
  exact ⟨finite_valuation_data, admissibility_condition_2, base_hypothesis_2, table, exists_universal_chart_overlap, abs_val_of_signed_pairing, compatibility_hypothesis_5, structural_hypothesis_12, valuation_differential_of_coordinates, valuation_differential_condition_6⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
