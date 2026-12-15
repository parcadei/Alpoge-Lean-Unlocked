module
public import P.IntermediateNumberFieldCondition_M14192
public import P.EmbeddingBoundOfBoundedValues_M86538
public import P.PrimrecFieldBound_M62637
public import P.IntegralPolynomialExtensionLemma_M70507
public import P.LogHeightNatCastLeFinrankMulLog_M96576
public import P.PrimrecNatPow_M37290
public import P.ComputableFieldBoundOfComponents_M49449
public import P.BoundedFrameOfValuationEq_M76903
public import P.PrimrecLeadingDataProjection_M23023
public import P.LogHeightNatCastLeFinrankMulLog_M97977
public import P.IntegerHeightMulLe_M53016
public import P.ComputableNatMul_M87310
public import P.WeightedCoefficientTableComparison_M28764
public import P.LiftedVariableMemWeightFiltrationOne_M12110
public import P.SupportCardLeOfTotalDegree_M68993
public import P.PrimrecFactorial_M66139
public import P.CoeffMonicCompletion_M94738
public import P.RelativeFieldBound_M52574
public import P.ComputableNatMul_M14171
public import P.NestedMonomialSumExpansion_M38121
public import P.NumberFieldExtensionBound_M15682
public import P.LogHeightIntLeOfAbsLe_M88499
public import P.ValuationAevalMapLeOne_M78379
public import P.RealParameterBound_M79065
public import P.JacobianBoundMono_M04888
public import P.CastFinsuppWeight_M63442
public import P.EvalWittVariable_M11528
public import P.PolynomialBranchSpec_M50940
public import P.ExistsJointModularModel_M33461
public import P.AevalIntegerCast_M72544
public import P.FgAdjoinAndIsTranscendenceBasis_M68133
public import P.MemWeightFiltrationMono_M04620
public import P.WittLevelRepresentationBound_M40525
public import P.MapAevalInt_M76833
public import P.JacobianBoundMono_M13703
public import P.PolynomialSizeSumLe_M16278
public import P.ComputableListBound_M45379
public import P.IntermediateFieldConditionHolds_M49842
public import P.NumberFieldMatrixComparison_M10467

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem computable_arithmetic_bound_4 : skolem_positivity :=
  number_field_extension_condition_136 absolute_value_computability
    (intermediate_number_field_condition_10 primrec_field_bound computable_extension_bound
      computable_finset_bound_3 integral_computability intermediate_field_computability)
    (intermediate_field_bound_3 number_field_polynomial_computability dedekind_field_condition_of_quartic_bound)
    (primrec_number_field_bound_1 dedekind_field_condition_of_quartic_bound)
    (number_field_extension_bound_12 computable_integer_ring_bound computable_ideal_bound
      computable_norm_bound integral_computability intermediate_field_computability)
    (dedekind_extension_bound_3 number_field_polynomial_computability dedekind_field_condition_of_quartic_bound)
    (number_field_height_bound_10 dedekind_field_condition_of_quartic_bound) dedekind_extension_condition_holds_3
    (relative_field_bound dedekind_field_condition_of_quartic_bound) computable_polynomial_height
    number_field_finset_estimate_1

theorem computable_uniform_bound : mv_polynomial_degree_condition_8 :=
  polynomial_parametrization (polynomial_bound_5 sparse_polynomial_rules_hold)
    list_bound (eventual_polynomial_bound computable_list_condition)

theorem polynomial_condition_of_bound_1 (B : ℕ → ℕ) (hB : Computable B) (hC : w_arith.polynomial_bound_condition B) :
    multivariate_polynomial_condition_7 :=
  jacobian_polynomial_estimate
    (polynomial_bounds_computable B hB hC computable_list_bound_3 computable_degree_bound_6)
    computable_uniform_bound

theorem skolem_positivity_of_computable_bound (B : ℕ → ℕ) (hB : Computable B) (hC : w_arith.polynomial_bound_condition B) :
    skolem_positivity_1 :=
  field_generation_bound (polynomial_condition_of_bound_1 B hB hC) mv_polynomial_condition_holds
    computable_coefficient_bound_2 intermediate_field_condition_holds_5 computable_polynomial_bound_6
    prime_field_polynomial_criterion_2 prime_finite_condition_holds prime_ring_statement
    computable_arithmetic_bound_4 dedekind_field_statement absolute_value_computability

theorem exists_computable_arithmetic_majorant (B : ℕ → ℕ) (hB : Computable B) (hC : w_arith.polynomial_bound_condition B)
    (hθ : exists_computable_polynomial_bound_parameters) :
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ uniform_matrix_estimate_on_multiples M₀ C :=
  computable_polynomial_family_bound_2 hθ (skolem_positivity_of_computable_bound B hB hC) number_field_extension_computability
    integer_ring_field_criterion

theorem computable_arithmetic_of_effective_bounds (B : ℕ → ℕ) (hB : Computable B) (hC : w_arith.polynomial_bound_condition B)
    (hθ : exists_computable_polynomial_bound_parameters) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ}
    (h_arg_13889 : Computable₂ M₁) (h_arg_3806 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h_arg_9019 : Computable M₂) (h₁ : degree_bound_compatible M₁ C₁) (h₂ : polynomial_threshold_condition M₂)
    (hd : theta_value_rank_two_factorization) : computable_uniform_polynomial_bounds := by
  obtain ⟨h_arg_6864, C₈, h_arg_6771, h_arg_10209, h₈⟩ := exists_computable_arithmetic_majorant B hB hC hθ
  exact computable_combined_matrix_bound h_arg_13889 h_arg_3806 h_arg_9019 h_arg_6771 h_arg_10209 h₁ h₂ h₈ hd

end w_arith.AbelianHeights_1
