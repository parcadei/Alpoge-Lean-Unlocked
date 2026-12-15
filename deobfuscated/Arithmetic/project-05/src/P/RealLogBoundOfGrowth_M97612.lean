module
public import P.NaturalInequalityAtOne_M24061
public import P.RadicalLeFourPowLog_M62765
public import P.RealLogEstimate_M70427
public import P.TwoAddFourLogFourLe_M81138
public import P.PowAddNeZeroOfNatAbsLe_M65239
public import P.FiniteIntegerSetCondition_M89250
public import P.DoubleMulPowLePow_M76258
public import P.WeightedIntegerMatrixBound_M32414
public import P.RelationEvaluationCompatibility_M70504
public import P.PrimrecMul_M12449
public import P.PrimrecPow_M83571

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

theorem real_log_bound_of_growth {K : ℕ → ℕ} (hK : growth_bound_condition K) :
    log_threshold_condition (logarithmic_size_bound (K 0)) :=
  log_estimate_of_factorial_shift hK radical_le_four_pow_log real_log_estimate_11
    factorial_shift_estimate

theorem finite_log_bound_of_growth {K : ℕ → ℕ} (hK : growth_bound_condition K) :
    uniform_log_threshold (scaled_logarithmic_bound (K 0)) :=
  log_count_of_base_bound hK radical_le_four_pow_log effective_count_base_estimate

theorem finite_majorant_of_growth {K : ℕ → ℕ} (hK : growth_bound_condition K) :
    log_growth_condition_2 (iterated_size_bound_1 K) :=
  finite_count_of_uniform_bound hK prime_nat_criterion finite_integer_set_condition finite_count_bound_holds_1
    uniform_count_bound_of_family_1 count_threshold_of_bound

theorem joint_computability_of_bounds {K : ℕ → ℕ} (hK : Computable K) :
    Computable (logarithmic_size_bound (K 0)) ∧ Computable₂ (scaled_logarithmic_bound (K 0)) ∧
      Computable (iterated_size_bound_1 K) := by
  obtain ⟨hF, hP⟩ := finite_nat_set_condition_holds
  refine ⟨(hF.comp (Primrec.const (K 0)) Primrec.id).to_comp, ?_,
    finite_nat_set_estimate.2 K hK⟩
  exact (hP.comp (Primrec.pair (Primrec.const (K 0)) Primrec.id)).to_comp

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
