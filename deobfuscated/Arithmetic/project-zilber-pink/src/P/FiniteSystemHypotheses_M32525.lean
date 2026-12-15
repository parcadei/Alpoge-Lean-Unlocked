import P.DefinableFormulaExistsArrays_M21608
import P.FiniteIndexSpanMono_M45632
import P.AlgebraicDescentMul_M20983

set_option autoImplicit false
namespace is_admissible_matrix.complex_span_of_rational_vectors
open is_admissible_matrix.galois_equivariant_correspondence_growth

structure FiniteSystemHypotheses : Prop where
  h0 : integral_differential_tensor_lattice
  h1 : intermediate_field_relation_hypothesis
  n1 : exists_symplectic_action_with_shift
  power_growth_estimate_of_le_pow : complex_binary_matrix
  nz : number_field_galois_condition_1
  p1 : scaled_corrections_mem_valuation_subring
  transpose_mul_form_eq_form_mul : height_condition_finitely_generated_subfield
  rel : siegel_family_number_field_valuation_condition
  bracket_quadratic_form_le : has_maximal_galois_displacement
  eva_104 : galois_extension_condition_3
  number_field_condition_18 : galois_coordinate_condition
  eventually_residue_span_bound : norm_bound_galois_field_condition
  eval_sum_elim_eq_algebra_map_mul : mv_polynomial_degree_bound_1
  pt : ThetaDivisionTower
  dg : affine_lie_arithmetic_point_transfer
  c1 : exists_dvd_of_box_dimension
  c2 : card_common_zeros_le_of_not_dvd
  submodule_condition_2 : finite_index_span_of_specializations
  beta : complex_span_of_rational_vectors.number_field_condition_1

theorem field_condition_of_finite_system (x : Ext) (h : FiniteSystemHypotheses) : uniform_height_bound_condition_2 :=
  number_field_matrix_criterion_3 x h.h0 h.h1 h.number_field_condition_18 h.beta h.c2 (exists_residue_relation_for_swap_matrix x) (extension_submodule_condition x) h.submodule_condition_2 (number_field_matrix_bound_3 x h.h0 h.h1 h.n1 h.eventually_residue_span_bound h.eval_sum_elim_eq_algebra_map_mul h.pt h.dg
    (partial_derivative_relations h.h0 h.h1 h.n1 h.power_growth_estimate_of_le_pow h.nz h.transpose_mul_form_eq_form_mul (definable_formula_exists_arrays h.h1 h.p1 h.bracket_quadratic_form_le) h.eva_104 h.rel) (number_field_matrix_reduction_1 x) (mem_centralizer_of_ad_zero x) h.c1)

theorem modular_condition_of_extension (x : Ext) : differential_height_or_witt_bound := number_field_frame_estimate x (extension_submodule_condition x)

end is_admissible_matrix.complex_span_of_rational_vectors
