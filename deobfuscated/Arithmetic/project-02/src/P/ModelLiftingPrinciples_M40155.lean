import P.PolynomialSizeBounds_M48038

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)

def admissibility_condition : Prop := local_section_box_parametrization → valuation_bound_condition_1

def meromorphic_valuation_of_analytic_conditions : Prop := analytic_differentiation_condition → analytic_splitting_after_power_substitution → local_section_box_parametrization → meromorphic_valuation_condition_3

def consistency_condition : Prop := CoreHypotheses → valuation_comparison_condition_38

def meromorphic_valuation_of_comparison : Prop := CoreHypotheses → local_section_box_parametrization → meromorphic_valuation_condition_2 → valuation_comparison_condition_38 → meromorphic_valuation_condition

def reduction_hypothesis_1 : Prop := CoreHypotheses → meromorphic_valuation_condition_3 → meromorphic_valuation_condition_1

def valuation_independence_bound_2 : Prop := CoreHypotheses → meromorphic_valuation_condition_1 → DifferentialExactness

def growth_condition : Prop := DifferentialExactness → Pol_100

def nondegeneracy_condition : Prop := CoreHypotheses → meromorphic_order_condition

def core_reduction_condition_1 : Prop := CoreHypotheses → meromorphic_reduction_condition

def basic_compatibility : Prop := meromorphic_continuity_condition_1 → CoreHypotheses → exists_compatible_valued_derivations → local_section_box_parametrization → valuation_bound_condition_1 → meromorphic_valuation_condition → meromorphic_valuation_condition_1 → DifferentialExactness → Pol_100 → meromorphic_order_condition → meromorphic_reduction_condition → valuation_differential_condition

structure ModelLiftingPrinciples : Prop where
  valuation_property_1 : exists_compatible_valued_derivations
  core_condition_12 : local_section_box_parametrization
  regularity_condition_2 : admissibility_condition
  comparison_condition_7 : meromorphic_valuation_of_analytic_conditions
  residue_data_1 : meromorphic_valuation_condition_2
  compatibility_condition_10 : consistency_condition
  base_condition_10 : meromorphic_valuation_of_comparison
  core_condition_20 : reduction_hypothesis_1
  filtered_piece_le_homogeneous_image : valuation_independence_bound_2
  size : growth_condition
  valuation_of_core : nondegeneracy_condition
  integrality_of_core : core_reduction_condition_1
  algebra_condition_of_core_hypotheses : basic_compatibility

theorem valuation_differential_of_model_lifting (meromorphic_condition : meromorphic_continuity_condition_1) (cells : CoreHypotheses) (analytic_continuity_eq_1 : analytic_differentiation_condition) (analytic_fin_spec : analytic_splitting_after_power_substitution) (h : ModelLiftingPrinciples) :
    valuation_differential_condition := by
  have valuation_property_1 : exists_compatible_valued_derivations := h.valuation_property_1
  have core_condition_12 : local_section_box_parametrization := h.core_condition_12
  have regularity_condition_2 : valuation_bound_condition_1 := h.regularity_condition_2 core_condition_12
  have comparison_condition_7 : meromorphic_valuation_condition_3 := h.comparison_condition_7 analytic_continuity_eq_1 analytic_fin_spec core_condition_12
  have residue_data_1 : meromorphic_valuation_condition_2 := h.residue_data_1
  have compatibility_condition_10 : valuation_comparison_condition_38 := h.compatibility_condition_10 cells
  have base_condition_10 : meromorphic_valuation_condition := h.base_condition_10 cells core_condition_12 residue_data_1 compatibility_condition_10
  have core_condition_20 : meromorphic_valuation_condition_1 := h.core_condition_20 cells comparison_condition_7
  have filtered_piece_le_homogeneous_image : DifferentialExactness := h.filtered_piece_le_homogeneous_image cells core_condition_20
  have size : Pol_100 := h.size filtered_piece_le_homogeneous_image
  have valuation_of_core : meromorphic_order_condition := h.valuation_of_core cells
  have integrality_of_core : meromorphic_reduction_condition := h.integrality_of_core cells
  have algebra_condition_of_core_hypotheses : valuation_differential_condition := h.algebra_condition_of_core_hypotheses meromorphic_condition cells valuation_property_1 core_condition_12 regularity_condition_2 base_condition_10 core_condition_20 filtered_piece_le_homogeneous_image size valuation_of_core integrality_of_core
  exact algebra_condition_of_core_hypotheses

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
