import P.ExistsCountableCompatibleExtension_M08416
import P.ExistsJointModularModel_M34108
import P.ExistsGluedResidueData_M36312

namespace w_arith.Flat
open w_arith.AllDegreesForm_1

structure ConductorRingHypotheses : Prop where
  ring : dedekind_ideal_condition_4
  scalar_mul_matrix_eq_zero : different_smul_kaehler_d_eq_zero
  conductor : exists_taylor_substitution_congruent
  abelian_height_galois_bound : arithmetic_polynomial_condition_89
  element : prime_set_extension_condition
  arch : dedekind_integer_condition
  place : ideal_field_finiteness
  auxiliary_bivariate_family : prime_set_support_condition
  log_estimate_eq : prime_set_enlargement_condition
  values : compatible_extension_domain_condition
  identity : witt_span_polynomial_reduction
  disjoint_average_norm_dist_bounds : compatible_extension_ideal_condition
  formula : ideal_index_criterion

theorem index_condition_of_linear_independence (h : ConductorRingHypotheses) (hc : fractional_ideal_approximation_at_infinity) (hb : integral_basis_linear_independence_condition) (hr : integral_basis_independence_condition) :
    nat_predicate_condition :=
  h.formula (h.log_estimate_eq (h.element (h.abelian_height_galois_bound h.scalar_mul_matrix_eq_zero h.conductor) hb) (h.arch hc) (h.place hb hr))
    (h.values h.ring (h.auxiliary_bivariate_family hc)) h.identity h.disjoint_average_norm_dist_bounds

namespace LieFactorIsomorphism
structure ModelLiftingPrinciples : Prop where
  two : vanishing_differential_condition_1
  loc : number_field_polynomial_condition_23
  second : polynomial_relation_condition_84
  mat_110 : polynomial_evaluation_condition_8
  theta_table_of_lists : substitution_of_integral_polynomial_tests
  mono : is_squarefree_specialization
  step : fixed_degree_log_reduction
  filtered_piece_le_homogeneous_image : exists_bounded_singular_etale_chart
  base : auxiliary_core_condition
  choice : archimedean_bound_4
  witt_variable_renaming_of_polynomial_bounds : dedekind_arithmetic_condition_15
  finite : admissible_family_bound
  infinite : dedekind_ring_of_linear_independence
  sums_1 : dedekind_field_bound
  cover : weighted_norm_dedekind_bound
  slope : slope_two_of_diagonal_degree_bounds

theorem slope_two_of_quadratic_reindexing (h : ConductorRingHypotheses) (s : ModelLiftingPrinciples) (hc : fractional_ideal_approximation_at_infinity) (hb : integral_basis_linear_independence_condition) (hr : integral_basis_independence_condition)
    {E : ℕ} {B : ℕ → ℕ → ℕ} (hE : 2 ≤ E) (hB : ∀ a, 2 ≤ a → polynomial_bound_condition_7 E 2 a (B a)) :
    SlopeTwoWith_1 (diagonal_bound fun a => sequence_bound_3 (B (5 * a ^ 2))) E :=
  have loc := s.loc h.scalar_mul_matrix_eq_zero
  s.slope h.disjoint_average_norm_dist_bounds (s.base hb)
    (s.cover s.two loc s.choice (s.finite h.ring s.two loc (s.witt_variable_renaming_of_polynomial_bounds hc)) (s.infinite h.ring s.two loc hb) s.sums_1
      s.filtered_piece_le_homogeneous_image (s.step s.second) s.mono)
    (s.theta_table_of_lists s.second (s.mat_110 s.second)) E _ hE fun a ha =>
      index_condition_of_linear_independence h hc hb hr E 2 a _ two_pos ha (hB _ (by nlinarith))
end LieFactorIsomorphism

end w_arith.Flat
