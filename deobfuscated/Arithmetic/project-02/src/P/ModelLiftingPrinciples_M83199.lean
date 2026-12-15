import P.Value_M83667

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open Genus_1.OppositeUnipotentFactorization

def determinant_congruence : Prop := number_field_absolute_value_condition_33 → determinant_mod_image_ideal_condition → number_ring_ideal_factorization_condition

def polynomial_condition_of_monotone_bounds : Prop := intermediate_field_valuation_extension_condition → homogeneous_relation_or_gradient_height_bound

def integral_discriminant_condition : Prop := intermediate_field_valuation_extension_condition → TranscendentalPlaceData

def chart_discriminant_condition : Prop := intermediate_field_valuation_extension_condition → absolute_value_comparison_4

def discriminant_bound : Prop := number_field_absolute_value_condition_33 → rank_one_valuation_condition

def discriminant_condition_6 : Prop := number_field_absolute_value_condition_33 → rank_one_valuation_condition → archimedean_height_hypothesis

def discriminant_condition_1 : Prop := CoreHypotheses → number_field_absolute_value_comparison_2

def discriminant_condition_10 : Prop := number_field_absolute_value_comparison_2 → valued_extension_bound

def integral_growth_transfer : Prop := number_field_absolute_value_condition_33 → integral_field_extension_condition_2

def discriminant_condition_7 : Prop := number_field_absolute_value_comparison_2 → integral_field_extension_condition_2 → curve_open_pair_data

def plane_model_of_curve_open_pair : Prop := CoreHypotheses → curve_open_pair_data → PlaneModel_1

def discriminant_condition : Prop := CoreHypotheses → number_field_absolute_value_comparison_2 → integral_field_extension_condition_2 → PlaneModel_1 → absolute_value_product_condition_1

def discriminant_condition_11 : Prop := CoreHypotheses → global_abs_value_bound

def discriminant_condition_4 : Prop := CoreHypotheses → global_abs_value_bound → finite_place_subring_valuation_extension

def number_field_discriminant_condition : Prop := CoreHypotheses → finite_place_subring_valuation_extension → iterated_derivative_bounds_outside_finite_set

def polynomial_discriminant_criterion : Prop := CoreHypotheses → number_field_absolute_value_comparison_2 → valued_extension_bound → PlaneModel_1 → absolute_value_product_condition_1 → global_abs_value_bound → finite_place_subring_valuation_extension →
    CyclicInvariantDivisor

def discriminant_condition_3 : Prop := DenseRationalPlaceSystem.log_height_comp_algebra_map_eq_finrank_mul → DenseRationalPlaceSystem.number_field_absolute_value_condition_12 → number_ring_ideal_factorization_condition → homogeneous_relation_or_gradient_height_bound → TranscendentalPlaceData →
    absolute_value_comparison_4 → archimedean_height_hypothesis → CyclicInvariantDivisor → absolute_value_growth_condition_2

def valuation_bounds_of_height_lift : Prop := absolute_value_growth_condition_2 → GeometricAuxiliaryHypotheses

structure ModelLiftingPrinciples : Prop where
  exists_syzygy_factor : number_field_absolute_value_condition_33
  ideal_matrix_property : determinant_mod_image_ideal_condition
  discriminant : determinant_congruence
  scale_reduction_of_atlas : intermediate_field_valuation_extension_condition
  polynomial_discriminant_eq : polynomial_condition_of_monotone_bounds
  nodal : integral_discriminant_condition
  ring_identity_eq : chart_discriminant_condition
  exists_injective_partition_area_formula : discriminant_bound
  polynomial_differential_eq : discriminant_condition_6
  discriminant_identity_1 : discriminant_condition_1
  position : discriminant_condition_10
  kernel : integral_growth_transfer
  cech : discriminant_condition_7
  discriminant_index_eq : plane_model_of_curve_open_pair
  discriminant_identity : discriminant_condition
  finite_index_bound_5 : discriminant_condition_11
  iterated_derivative_bound_of_abelian_condition : discriminant_condition_4
  number_field_ideal_finset : number_field_discriminant_condition
  pointed : polynomial_discriminant_criterion
  discriminant_ring_identity : discriminant_condition_3
  independence_bounds_of_model_lifting_jump : valuation_bounds_of_height_lift

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples)
    (rational_place_condition_3 : DenseRationalPlaceSystem.log_height_comp_algebra_map_eq_finrank_mul)
    (h_arg_8089 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12)
    (cells : CoreHypotheses) : GeometricAuxiliaryHypotheses ∧ iterated_derivative_bounds_outside_finite_set := by
  have exists_syzygy_factor : number_field_absolute_value_condition_33 := s.exists_syzygy_factor
  have ideal_matrix_property : determinant_mod_image_ideal_condition := s.ideal_matrix_property
  have discriminant : number_ring_ideal_factorization_condition := s.discriminant exists_syzygy_factor ideal_matrix_property
  have scale_reduction_of_atlas : intermediate_field_valuation_extension_condition := s.scale_reduction_of_atlas
  have polynomial_discriminant_eq : homogeneous_relation_or_gradient_height_bound := s.polynomial_discriminant_eq scale_reduction_of_atlas
  have nodal : TranscendentalPlaceData := s.nodal scale_reduction_of_atlas
  have ring_identity_eq : absolute_value_comparison_4 := s.ring_identity_eq scale_reduction_of_atlas
  have exists_injective_partition_area_formula : rank_one_valuation_condition := s.exists_injective_partition_area_formula exists_syzygy_factor
  have polynomial_differential_eq : archimedean_height_hypothesis := s.polynomial_differential_eq exists_syzygy_factor exists_injective_partition_area_formula
  have discriminant_identity_1 : number_field_absolute_value_comparison_2 := s.discriminant_identity_1 cells
  have position : valued_extension_bound := s.position discriminant_identity_1
  have kernel : integral_field_extension_condition_2 := s.kernel exists_syzygy_factor
  have cech : curve_open_pair_data := s.cech discriminant_identity_1 kernel
  have discriminant_index_eq : PlaneModel_1 := s.discriminant_index_eq cells cech
  have discriminant_identity : absolute_value_product_condition_1 := s.discriminant_identity
    cells discriminant_identity_1 kernel discriminant_index_eq
  have finite_index_bound_5 : global_abs_value_bound := s.finite_index_bound_5 cells
  have iterated_derivative_bound_of_abelian_condition : finite_place_subring_valuation_extension := s.iterated_derivative_bound_of_abelian_condition cells finite_index_bound_5
  have number_field_ideal_finset : iterated_derivative_bounds_outside_finite_set := s.number_field_ideal_finset cells iterated_derivative_bound_of_abelian_condition
  have pointed : CyclicInvariantDivisor := s.pointed
    cells discriminant_identity_1 position discriminant_index_eq discriminant_identity finite_index_bound_5 iterated_derivative_bound_of_abelian_condition
  have discriminant_ring_identity : absolute_value_growth_condition_2 := s.discriminant_ring_identity
    rational_place_condition_3 h_arg_8089 discriminant polynomial_discriminant_eq nodal ring_identity_eq polynomial_differential_eq pointed
  have independence_bounds_of_model_lifting_jump : GeometricAuxiliaryHypotheses := s.independence_bounds_of_model_lifting_jump discriminant_ring_identity
  exact ⟨independence_bounds_of_model_lifting_jump, number_field_ideal_finset⟩

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
