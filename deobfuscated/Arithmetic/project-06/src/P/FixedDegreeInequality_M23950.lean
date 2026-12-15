import P.ExistsAlgClosedValuationExtension_M27266
import P.ExponentGrowth_M14770
import P.NumberFieldPrimeConditionHolds_M83097
import P.NumberFieldPolynomialConditionHolds_M76813
import P.PrimeConditionOverNumberFields_M14290
import P.LocalSubmoduleConditionHolds_M95494
import P.ExistsThresholdForLogBound_M03402
import P.PrimeFieldConditionHolds_M29496
import P.PrimeBoundOverNumberField_M14569
import P.LocalLogHeightSumBound_M37283
import P.NumberFieldLogCondition_M43372
import P.InequalityFixedDegree_M46991
import P.NumberFieldPolynomialBoundSpec_M15878
import P.NumberFieldPrimeConditionHolds_M09646
import P.ArithmeticMatrixConditionHolds_M88227
import P.ExistsMapOfProjectiveRelations_M49024

namespace w_arith.AllDegreesForm_1.Bounded_1
open Ari_102 ridout_form_condition

theorem vertex_label_construction : LieFactorIsomorphism.AlmostSuperadditiveObservable := fun F _ _ T s m J hyp one blo_104 =>
  NumberFieldPrimeSets.Bounded_1.prime_level_descent (local_submodule_condition_holds (G.exponent_growth.elim nonempty_dense_rational_places)) NumberFieldPrimeSets.Bounded_1.number_field_prime_condition_holds_5
    EquivariantRadialContraction.prime_condition_for_number_fields
    (prime_condition_over_number_fields number_field_prime_condition_holds_3 number_field_polynomial_condition_holds_16) number_field_prime_condition_holds_6 arithmetic_matrix_condition_holds_1 (prime_bound_over_number_field ExactFibreBounds.prime_field_condition_holds_2)
    NumberFieldPrimeSets.Bounded_1.exists_map_of_projective_relations NumberFieldPrimeSets.Bounded_1.model_lifting_principles_1 F T s m J hyp one (by rwa [NumberFieldPrimeSets.Bounded_1.number_field_size_bound, add_comm])

theorem fixed_degree_inequality : InequalityFixedDegree_1 := fun t F _ _ x h₀ h₁ => by
  have := LieFactorIsomorphism.explicit_arithmetic_approximation_bound vertex_label_construction t F x h₀ h₁
  rwa [LieFactorIsomorphism.hom_congruence_of_trace_nondegenerate, add_comm _ (log_discriminant F)] at this

theorem vojta_bound_double_tower : vojta_bound_condition fun t => AbcStatement_1.tower_1 2 (2 ^ 16 * (t + 2)) := LieFactorIsomorphism.vojta_bound_tower_of_almost_superadditive vertex_label_construction

theorem number_field_log_condition_holds : number_field_log_condition_1 := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : AbcStatement_1.tower_1 2 (2 ^ 16 * (t + 2)) ≤ AbcStatement_1.tower_1 3 (2 ^ 13 * (t + 2)) :=
    E.finite_set_log_bound.tower_monotone 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ AbcStatement_1.tower_1 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (LieFactorIsomorphism.explicit_arithmetic_approximation_bound vertex_label_construction t F x h₀ h₁).trans (add_le_add le_rfl
    (((LieFactorIsomorphism.discriminant_and_growth_bounds _ F).2.1 _ _ C).trans ((LieFactorIsomorphism.discriminant_and_growth_bounds _ F).2.2.2.1 _ _ e)))
  rwa [LieFactorIsomorphism.hom_congruence_of_trace_nondegenerate, add_comm _ (log_discriminant F)] at this

theorem matrix_coordinate_complexity_bound {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    LieFactorIsomorphism.polynomial_height_estimate q (1 / (t + 1)) (LieFactorIsomorphism.polynomial_height_bound_2 (LieFactorIsomorphism.trace_congruence_successor_bound q t)) (LieFactorIsomorphism.theta_fourier_term q t) :=
  LieFactorIsomorphism.matrix_height_approximation vertex_label_construction hq t

theorem multivariate_bound_holds : polynomial_height_bound_5 tower_index_1 := number_field_polynomial_bound_spec_1 vertex_label_construction

theorem integral_bound_holds : uniform_integral_parameter_bound number_field_size_bound_2 := explicit_integral_bound vertex_label_construction

theorem multivariate_field_bound_holds : integral_bound_condition_3 arithmetic_growth_function_1 := explicit_number_field_polynomial_bound vertex_label_construction

theorem ackermann_height_bound_4 : height_bound_with_error.ExplicitInequalities_1.coset_bound_condition fun g => ack 12 (g + 5) := explicit_inequalities_ackermann vertex_label_construction

theorem log_and_finite_bounds_of_curve_bounds : real_log_bound_condition_1 := logarithmic_estimate_holds vertex_label_construction

end w_arith.AllDegreesForm_1.Bounded_1
