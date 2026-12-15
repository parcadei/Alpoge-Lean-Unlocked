import P.ValuationIntegralityCriterion_M56533

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
open OppositeUnipotentFactorization

def core_residue_condition : Prop := CoreHypotheses → ValuationIntegralityCriterion

def ring_hypothesis_1 : Prop := CoreHypotheses → residue_approximation_by_base_field → ValuationIntegralityCriterion → intermediate_field_valuation_principle

def polynomial_system_of_core_hypotheses : Prop := CoreHypotheses → divisor_space_polynomial_system_condition

def prime_power_bound_of_measure_uniformity : Prop := CoreHypotheses → prime_power_bound_condition

def core_analytic_condition_1 : Prop := CoreHypotheses → intermediate_field_valuation_principle → divisor_space_polynomial_system_condition → prime_power_bound_condition → equivariant_radial_contraction_principle

def auxiliary_hypothesis_11 : Prop := DenseRationalPlaceSystem.number_field_absolute_value_condition_12 → CoreHypotheses → divisor_space_polynomial_system_condition → prime_power_bound_condition → torus_place_compatibility → global_valuation_estimate

def valuation_derivation_of_height_transfer : Prop := CoreHypotheses → divisor_space_polynomial_system_condition → prime_power_bound_condition → global_valuation_estimate → valuation_derivation_condition_2

def core_estimate_condition : Prop := EquivariantRadialContraction → meromorphic_continuity_condition_1 → number_field_local_condition_17

def differential_valuation_of_signed_pairings : Prop := prime_power_bound_condition → number_field_local_condition_17 → differential_valuation_condition_1

structure ModelLiftingPrinciples : Prop where
  valuation_restriction_2 : residue_approximation_by_base_field
  pow_dvd_of_mem_sup_span : core_residue_condition
  maximal : ring_hypothesis_1
  valued_polynomial_data : polynomial_system_of_core_hypotheses
  prime_power_bound : prime_power_bound_of_measure_uniformity
  base_hypothesis_5 : core_analytic_condition_1
  aeval_unramified_of_derivations_eq_zero : torus_place_compatibility
  field_condition_of_prime_power_bound : auxiliary_hypothesis_11
  compatibility_hypothesis_5 : valuation_derivation_of_height_transfer
  polynomial_size : core_estimate_condition
  structural_hypothesis_12 : differential_valuation_of_signed_pairings
  rational_place_reduction : core_arithmetic_condition_2

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples)
    (exists_bihomogeneous_coordinates : EquivariantRadialContraction)
    (meromorphic_condition : meromorphic_continuity_condition_1)
    (h_arg_8089 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12)
    (cells : CoreHypotheses) : IntegralDerivationHypotheses := by
  have valuation_restriction_2 : residue_approximation_by_base_field := s.valuation_restriction_2
  have pow_dvd_of_mem_sup_span : ValuationIntegralityCriterion := s.pow_dvd_of_mem_sup_span cells
  have maximal : intermediate_field_valuation_principle := s.maximal cells valuation_restriction_2 pow_dvd_of_mem_sup_span
  have valued_polynomial_data : divisor_space_polynomial_system_condition := s.valued_polynomial_data cells
  have prime_power_bound : prime_power_bound_condition := s.prime_power_bound cells
  have base_hypothesis_5 : equivariant_radial_contraction_principle := s.base_hypothesis_5
    cells maximal valued_polynomial_data prime_power_bound
  have aeval_unramified_of_derivations_eq_zero : torus_place_compatibility := s.aeval_unramified_of_derivations_eq_zero
  have field_condition_of_prime_power_bound : global_valuation_estimate := s.field_condition_of_prime_power_bound
    h_arg_8089 cells valued_polynomial_data prime_power_bound aeval_unramified_of_derivations_eq_zero
  have compatibility_hypothesis_5 : valuation_derivation_condition_2 := s.compatibility_hypothesis_5
    cells valued_polynomial_data prime_power_bound field_condition_of_prime_power_bound
  have polynomial_size : number_field_local_condition_17 := s.polynomial_size exists_bihomogeneous_coordinates meromorphic_condition
  have structural_hypothesis_12 : differential_valuation_condition_1 := s.structural_hypothesis_12 prime_power_bound polynomial_size
  have rational_place_reduction : core_arithmetic_condition_2 := s.rational_place_reduction
  exact ⟨base_hypothesis_5, compatibility_hypothesis_5, structural_hypothesis_12, rational_place_reduction⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
