import P.WeightedNormMulLe_M21367
import P.ModelLiftingPrinciples_M75159

namespace w_arith.Flat.One
open w_arith.AllDegreesForm_1 w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds

structure ModelLiftingPrinciples : Prop where
  line : polynomial_solution_condition
  extend : has_nondegenerate_form
  first : polynomial_size_condition_3
  second : number_field_multivariate_polynomial_condition_1
  values : mv_polynomial_relation_condition_3
  formula : coefficient_height_bound_3
  expansion_of_uniformizer : finite_place_sum_bounds
  base : auxiliary_core_condition
  finite : admissible_family_bound
  infinite : dedekind_ring_of_linear_independence
  sums_1 : dedekind_field_bound
  cover : weighted_norm_dedekind_bound
  slope : is_principal_ideal_condition

theorem effective_bound_of_model_lifting (h : ConductorRingHypotheses) (s : ModelLiftingPrinciples) (witt_variable_renaming_of_polynomial_bounds : LieFactorIsomorphism.dedekind_arithmetic_condition_15) (hc : fractional_ideal_approximation_at_infinity)
    (hb : integral_basis_linear_independence_condition) (hr : integral_basis_independence_condition) (cert : prime_sequence_growth 3 (polynomial_size_bound_add_three 3) (pow_four_half_size_sub_one 3) (polynomial_complexity_bound_9 3))
    {E : ℕ → ℕ} {B : ℕ → ℕ → ℕ → ℕ} (hE : ∀ n, 0 < n → 2 ≤ E n)
    (hB : ∀ n a, 0 < n → n ≤ a → polynomial_bound_condition_7 (E n) n a (B n a)) :
    SlopeOneWith_1 weighted_norm_parameter_bound (fun t => sequence_bound_3 (B (order (t + 1)) (7 * count_1 (t + 1))) (residue_degree_eq_finrank_of_surjective (t + 1)) + weighted_norm_parameter_bound t)
      fun t => E (order (t + 1)) :=
  have element := h.element (h.abelian_height_galois_bound h.scalar_mul_matrix_eq_zero h.conductor) hb
  have form := s.formula (h.log_estimate_eq element (h.arch hc) (h.place hb hr)) h.disjoint_average_norm_dist_bounds
    (s.values h.ring (h.values h.ring (h.auxiliary_bivariate_family hc)) (h.auxiliary_bivariate_family hc) (s.line hb hr)) (s.first s.extend)
    s.second
  s.slope (s.cover element (s.base hb) (s.finite (witt_variable_renaming_of_polynomial_bounds hc)) (s.infinite hb) s.sums_1 s.expansion_of_uniformizer cert) _
    (fun t => sequence_bound_3 (B (order (t + 1)) (7 * count_1 (t + 1)))) (fun _ => hE _ (Nat.succ_pos _)) fun t =>
      have three : 3 ≤ count_1 (t + 1) := le_max_of_le_left (by
        have : 0 < relation_term_weight (t + 1) ^ 2 := pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) 2
        omega)
      form _ _ _ _ (two_pos.trans_le (hE _ (Nat.succ_pos _))) (Nat.succ_pos _) three (hB _ _ (Nat.succ_pos _)
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))

end w_arith.Flat.One
