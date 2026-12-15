import P.NormalizedGapDataMap_M52045

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility
open Genus_1.PowerSeriesIntegralModel

structure LocalSectionAxioms : Prop where
  meromorphic_condition : meromorphic_continuity_condition_1
  cells : Genus_1.OppositeUnipotentFactorization.CoreHypotheses
  finite_valuation_data : ResidueMetricCompatibility
  base_hypothesis_2 : exists_divisor_with_noncoprime_reduction
  valuation_property_1 : exists_compatible_valued_derivations
  core_condition_12 : local_section_box_parametrization
  regularity_condition_2 : valuation_bound_condition_1
  residue_data_1 : meromorphic_valuation_condition_2
  compatibility_condition_10 : valuation_comparison_condition_38
  core_condition_20 : meromorphic_valuation_condition_1

def basic_bound_condition : Prop := LocalSectionAxioms → integral_projective_family_specialization

def auxiliary_bound_condition_6 : Prop := LocalSectionAxioms → normalized_gap_data_map

def arithmetic_finiteness_principle : Prop := LocalSectionAxioms → normalized_gap_data_map → valued_field_property_6

def structural_hypothesis_3 : Prop := LocalSectionAxioms → valued_field_property_6 → valued_field_bound

def auxiliary_condition_17 : Prop := LocalSectionAxioms → cyclic_reduction_with_non_coprime_image

def finiteness_condition_1 : Prop := LocalSectionAxioms → cyclic_reduction_with_quadruple_pair

def basic_compatibility : Prop := LocalSectionAxioms → integral_projective_family_specialization → normalized_gap_data_map → valued_field_property_6 → valued_field_bound → cyclic_reduction_with_non_coprime_image →
    cyclic_reduction_with_quadruple_pair → valuation_differential_condition

structure ModelLiftingPrinciples : Prop where
  rational_finset : basic_bound_condition
  finite_ring_data : auxiliary_bound_condition_6
  polynomial_system_eq : arithmetic_finiteness_principle
  valuation_finset : structural_hypothesis_3
  polynomial_valuation_6 : auxiliary_condition_17
  coefficient_valuation_1 : finiteness_condition_1
  algebra_condition_of_core_hypotheses : basic_compatibility

theorem ModelLiftingPrinciples.top (h : ModelLiftingPrinciples) (algebraic_coordinates_of_basis : LocalSectionAxioms) : valuation_differential_condition := by
  have rational_finset : integral_projective_family_specialization := h.rational_finset algebraic_coordinates_of_basis
  have finite_ring_data : normalized_gap_data_map := h.finite_ring_data algebraic_coordinates_of_basis
  have polynomial_system_eq : valued_field_property_6 := h.polynomial_system_eq algebraic_coordinates_of_basis finite_ring_data
  have valuation_finset : valued_field_bound := h.valuation_finset algebraic_coordinates_of_basis polynomial_system_eq
  have polynomial_valuation_6 : cyclic_reduction_with_non_coprime_image := h.polynomial_valuation_6 algebraic_coordinates_of_basis
  have coefficient_valuation_1 : cyclic_reduction_with_quadruple_pair := h.coefficient_valuation_1 algebraic_coordinates_of_basis
  have algebra_condition_of_core_hypotheses : valuation_differential_condition := h.algebra_condition_of_core_hypotheses algebraic_coordinates_of_basis rational_finset finite_ring_data polynomial_system_eq valuation_finset
    polynomial_valuation_6 coefficient_valuation_1
  exact algebra_condition_of_core_hypotheses

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility
