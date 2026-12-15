import P.BoundedLatticePairs_M92253
import P.OrbitApproximationEvenScale_M53254
import P.MapAevalEqZeroOfKerLe_M21020

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations

def split_invariant_frame_mono : Prop := bounded_product_principle fun _ m V _ => ∀ A A', Ari_100 m A' → m.SplitInvariantFrame V A' → A' ≤ A → A ≤ m.Γ → m.SplitInvariantFrame V A
def dimension_hypothesis : Prop := admissible_weight.local_coordinate_bound_of_large_subset → ratio_data_of_finite_fiber_images → split_invariant_frame_mono → valuation_polynomial_of_uniformization → unit_valuation_locus_realization → parametrization_local_height_condition → repeated_block_matrix → orbit_data_product_and_uniqueness → kernel_vector_polynomial_valuation_condition → even_theta_relations_condition_1 → mv_polynomial_valuation_criterion → local_polynomial_valuation_condition → polynomial_valuation_condition_13 → algebraic_ratio_approximation →
  ∀ S, integral_matrix_polynomial_bound.even_theta_integrality S → scaled_measure_family.even_theta_condition S
def transformation_condition : Prop := integral_matrix_polynomial_bound.eventual_linear_change_height_criterion → valuation_comparison_condition_12 → ∀ S, integral_matrix_polynomial_bound.even_theta_integrality S → indexed_polynomial_row.number_field_valuation_property S

end finite_scale_index.ValuationLinearAlgebra
