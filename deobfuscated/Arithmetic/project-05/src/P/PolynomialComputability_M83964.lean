import P.PolynomialConditionOfAuxiliaryRelation_M75920
import P.CombinedDegreeEstimate_M41902
import P.FgAdjoinAndIsTranscendenceBasis_M04365
import P.PredSquareAddEqMulPred_M90997
import P.HouseZero_M17239
import P.WeightedLogarithmicDegreeBound_M12005
import P.FgAdjoinAndIsTranscendenceBasis_M48609
import P.FgAdjoinAndIsTranscendenceBasis_M44545
import P.ExistsSubsetShiftOfNormLe_M66270
import P.MemWeightFiltrationMono_M61570
import P.ComputableSelfPairing_M63282
import P.ComputationalBoundOfBlockEstimates_M55212
import P.ExistsMonicDivisionDegreeBound_M58283
import P.ZeroFamilyAdmissible_M37779
import P.PrimitiveRecursiveConditionHolds_M37572
import P.ComputableBlockSizeOfPrimitiveRecursio_M69720

namespace w_arith.D
open E

theorem polynomial_computability : witt_polynomial_nonvanishing_condition := polynomial_condition_of_auxiliary_relation (weighted_specialization_homogeneous number_field_polynomial_hypothesis_holds_3 residue_specialization_homogeneous)

def prime_case_bound (cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  combined_polynomial_bound_1 (combine_ternary_degree_bounds (derived_degree_bound auxiliary_degree_bound_2) cartier_operator_of_perfect_field) (combined_degree_bound_3 (recursive_degree_estimate_1 auxiliary_degree_bound_2) logarithmic_degree_bound_parameter)
    (ternary_function_degree_bound auxiliary_degree_bound_2)

theorem polynomial_bound_of_perfect_field_case {cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ} (hq : perfect_field_bound_condition cartier_operator_of_perfect_field) : uniform_triple_bound_condition (prime_case_bound cartier_operator_of_perfect_field) :=
  combined_degree_estimate_1 (derived_degree_condition auxiliary_degree_estimate_2) hq (fun h2 hr hs => recursive_degree_bound_spec_2 h2 hr hs)
    (polynomial_degree_bound_valid field_linear_independence number_field_polynomial_bound_holds_7 arithmetic_polynomial_condition_holds_14 field_independence_property curve_field_criterion_holds)

def auxiliary_integer_bound (cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := AnalyticDomainData constantZero_1 blockSize_1 (prime_case_bound cartier_operator_of_perfect_field)

theorem independent_sum_pair_auxiliary_bound {cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ} (hq : perfect_field_bound_condition cartier_operator_of_perfect_field) : independent_sum_pair_condition (auxiliary_integer_bound cartier_operator_of_perfect_field) :=
  independent_sum_pair_of_curve_bounds zero_family_admissible block_size_spec (polynomial_bound_of_perfect_field_case hq) polynomial_computability analytic_domain_condition_holds_1

theorem number_field_condition_of_bound {cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ} (hq : perfect_field_bound_condition cartier_operator_of_perfect_field) : exists_uniform_sharp_mordell_bound :=
  fun a N d => ⟨_, independent_sum_pair_auxiliary_bound hq a N d⟩

theorem computable_zero : Computable constantZero_1 :=
  MultiplicativeMajorantFamily.fueter_polya_conjecture_holds_2.2 _ _ ConstantFamily_1.component_count_le MultiplicativeMajorantFamily.fueter_polya_conjecture_holds_2.1

def arithmetic_computability_condition : Prop := ∀ cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => cartier_operator_of_perfect_field q.1 q.2.1 q.2.2) →
  Computable (fun q : ℕ × ℕ × ℕ => prime_case_bound cartier_operator_of_perfect_field q.1 q.2.1 q.2.2)

theorem computable_condition_of_ternary_map {cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ} (hq : perfect_field_bound_condition cartier_operator_of_perfect_field) (hc : arithmetic_computability_condition)
    (h_arg_4431 : Computable (fun q : ℕ × ℕ × ℕ => cartier_operator_of_perfect_field q.1 q.2.1 q.2.2)) : effective_mordell_sharp :=
  computational_bound_of_block_estimates computability_criterion_5 computable_zero (MultiplicativeMajorantFamily.computable_block_size_of_primitive_recursion MultiplicativeMajorantFamily.primitive_recursive_condition_holds MultiplicativeMajorantFamily.primitive_recursion_condition_holds) (hc cartier_operator_of_perfect_field h_arg_4431) zero_family_admissible
    block_size_spec (polynomial_bound_of_perfect_field_case hq) polynomial_computability analytic_domain_condition_holds_1

theorem number_field_bound_of_prime_case {cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ} (hq : perfect_field_bound_condition cartier_operator_of_perfect_field) : NumberFieldPolynomialData.exists_sharp_mordell_bound :=
  NumberFieldPolynomialData.number_field_polynomial_reduction_3 (number_field_condition_of_bound hq)

theorem computable_bound_of_prime_case {cartier_operator_of_perfect_field : ℕ → ℕ → ℕ → ℕ} (hq : perfect_field_bound_condition cartier_operator_of_perfect_field) (hc : arithmetic_computability_condition)
    (h_arg_4431 : Computable (fun q : ℕ × ℕ × ℕ => cartier_operator_of_perfect_field q.1 q.2.1 q.2.2)) : NumberFieldPolynomialData.exists_computable_sharp_mordell_bound :=
  NumberFieldPolynomialData.computability_reduction_1 (computable_condition_of_ternary_map hq hc h_arg_4431)

end w_arith.D
