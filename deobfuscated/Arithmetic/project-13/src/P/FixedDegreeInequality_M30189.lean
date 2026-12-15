import P.ExistsAlgClosedValuationExtension_M27266
import P.ExponentGrowth_M14770
import P.WittCoeffZeroNeOfUnit_M60283
import P.NumberFieldPolynomialConditionHolds_M00915
import P.PrimeConditionOverNumberFields_M03921
import P.ExistsJointModularModel_M30167
import P.ExistsThresholdForLogBound_M72686
import P.PrimeFieldConditionHolds_M57077
import P.PrimeBoundOverNumberField_M42603
import P.IdealEstimateLinearIndependence_M77753
import P.NumberFieldLogCondition_M43372
import P.InequalityFixedDegree_M46991
import P.PolynomialCostLeIterate_M11723
import P.HeightBoundOfDegreewiseEstimate_M26213
import P.NumberFieldPrimeConditionHolds_M39612
import P.FiniteSupportCriterion_M96868
import P.ExistsMapOfProjectiveRelations_M86846

namespace w_arith.AllDegreesForm_1.Bounded_1
open Ari_102

theorem observable_almost_superadditive : LieFactorIsomorphism.AlmostSuperadditiveObservable := fun F _ _ T s m J hyp one blo_104 =>
  NumberFieldPrimeSets.Bounded_1.prime_level_descent (local_submodule_condition_holds (G.exponent_growth.elim nonempty_dense_rational_places))
      NumberFieldPrimeSets.Bounded_1.number_field_prime_condition_holds_5
    EquivariantRadialContraction.prime_condition_for_number_fields
    (prime_condition_over_number_fields number_field_prime_condition_holds_3 number_field_polynomial_condition_holds_16) number_field_prime_condition_holds_6 arithmetic_matrix_condition_holds_1
        (prime_bound_over_number_field ExactFibreBounds.prime_field_condition_holds_2)
    NumberFieldPrimeSets.Bounded_1.exists_map_of_projective_relations NumberFieldPrimeSets.Bounded_1.model_lifting_principles_1 F T s m J hyp one
        (by rwa [NumberFieldPrimeSets.Bounded_1.number_field_size_bound, add_comm])

theorem fixed_degree_inequality : InequalityFixedDegree_1 := fun t F _ _ x h₀ h₁ => by
  have := LieFactorIsomorphism.explicit_arithmetic_approximation_bound observable_almost_superadditive t F x h₀ h₁
  rwa [LieFactorIsomorphism.hom_congruence_of_trace_nondegenerate, add_comm _ (log_discriminant F)] at this

theorem vojta_bound_double_tower : vojta_bound_condition fun t => AbcStatement_1.tower_1 2 (2 ^ 16 * (t + 2)) :=
  LieFactorIsomorphism.vojta_bound_tower_of_almost_superadditive observable_almost_superadditive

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
  have := (LieFactorIsomorphism.explicit_arithmetic_approximation_bound observable_almost_superadditive t F x h₀ h₁).trans (add_le_add le_rfl
    (((LieFactorIsomorphism.discriminant_and_growth_bounds _ F).2.1 _ _ C).trans ((LieFactorIsomorphism.discriminant_and_growth_bounds _ F).2.2.2.1 _ _ e)))
  rwa [LieFactorIsomorphism.hom_congruence_of_trace_nondegenerate, add_comm _ (log_discriminant F)] at this

end w_arith.AllDegreesForm_1.Bounded_1
