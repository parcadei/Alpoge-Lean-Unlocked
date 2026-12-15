module
public import P.TotalDegreeMapLe_M79888
public import P.TotalDegreePderivLeOfLeSucc_M44464
public import P.LiftedVariableMemWeightFiltrationOne_M88076
public import P.PderivRenameEqZero_M50816
public import P.EffectiveFormBoundedMono_M75432
public import P.ArithmeticWeightMulLe_M48748
public import P.ExistsJointModularModel_M28473
public import P.MultivariatePolynomialConditionHolds_M00378
public import P.PolynomialSizeSumLe_M02661
public import P.ExistsCommonDenominatorEqFinitePlacePr_M26299
public import P.IntegralPolynomialExtensionLemma_M99104
public import P.RealParameterBound_M68544
public import P.RealParameterBound_M70257
public import P.NumberFieldExtensionPrinciple_M09472
public import P.LogHeightNatCastLeFinrankMulLog_M59583
public import P.SupportCardLeOfTotalDegree_M43946
public import P.NumberFieldPolynomialPrinciple_M97630
public import P.LogHeightNatCastLeFinrankMulLog_M23800
public import P.MapAevalInt_M59233
public import P.WittLevelRepresentationBound_M08723
public import P.CoeffMonicCompletion_M10158
public import P.NumberFieldIntegrality_M13411
public import P.ExponentLeTotalDegree_M43089
public import P.LogHeightIntLeOfAbsLe_M12162
public import P.NumberFieldIntegralityCondition_M39067
public import P.ValuationAevalMapLeOne_M63672
public import P.IntegerHeightMulLe_M01256
public import P.FieldParameterCriterion_M53752
public import P.WeightedCoefficientTableComparison_M92115
public import P.JacobianBoundMono_M18396
public import P.ExistsGeometricBoundOfGenerators_M43436
public import P.AevalIntegerCast_M72544
public import P.FgAdjoinAndIsTranscendenceBasis_M68133
public import P.EvalWittVariable_M11528
public import P.PolynomialBranchSpec_M50940
public import P.PrimrecNatPow_M37290
public import P.ArithmeticProductLeDegreeBound_M00744
public import P.AevalDerivativeMinpolyNeZero_M03492
public import P.MapAevalInt_M76833
public import P.IntermediateFieldConditionHolds_M49842
public import P.SkolemPositivityOfComputableBound_M19045
public import P.NumberFieldMatrixComparison_M10467
public import P.PairingPolynomialBound_M05717

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def succ_at_double (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + 1

def generator_stage_bound (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + (G (2 * s) + 1) * s

def combined_recursive_degree_threshold (B G : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  combined_threshold_bound B (iterated_degree_bound_of_nat_map (succ_at_double G))
    (two_function_iteration_bound (succ_at_double G) (generator_stage_bound G))
    (fun _ _ => 0) fueter_polya_degree_bound_1 (fun _ => 0) packing_index_2

def field_extension_growth_bound (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  automorphy_index_bound (combined_growth_bound_3 G₁ G₂ (succ_at_double G))
    (combined_recursive_degree_threshold B G)

def auxiliary_degree_bound_3 (N _n a a' : ℕ) : ℕ :=
  composite_parameter_bound_1 pairing_polynomial_degree_bound
    (IntegralPolynomialHeights.bound packing_threshold packing_bound
      packing_count_2 packing_height_bound pairing_polynomial_bound_2)
    (combined_packing_bound packing_search_bound pairing_polynomial_bound_1)
    (fun N => packing_coefficient_bound_3 (pairing_polynomial_bound_1 N) N) packing_polynomial_degree_bound
    (fun N => packing_fiber_bound N (packing_coefficient_bound_2 N) (packing_polynomial_bound_2 N)
      (generator_bound N) (pairing_polynomial_bound_2 N))
    (nat_function_growth_bound pairing_polynomial_bound_1)
    (fun N => pairing_function (N, pairing_polynomial_bound_1 N))
    (fun N _ => packing_bound_transform pairing_polynomial_bound_1 N) packing_constant N a a'

def recursive_majorant_1 (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  auxiliary_growth_index (field_extension_growth_bound B G G₁ G₂) polynomial_pair_degree_bound
    packing_parameter (fun _ _ => 0) (fun n => 2 * (n + 1)) auxiliary_degree_bound_3
    pairing_polynomial_degree_bound

theorem effective_number_field_bound :
    auxiliary_relation_bound_condition (fun n => 2 * (n + 1)) auxiliary_degree_bound_3 :=
  number_field_polynomial_property_8 _ _ _ _ _ _ _ _ _ _ fueter_polya_condition_holds
    (number_field_integrality_28 _ _ _ _ _ number_field_extension_principle
      intermediate_field_estimate_3 number_field_finite_set_condition
      general_existence_theorem cone_extension_discriminant_bound)
    (core_bound_5 _ _ number_field_polynomial_principle_3
      core_bound_holds)
    (dedekind_number_field_condition_20 _ core_bound_holds)
    (number_field_integrality_condition_32 _ _ _ _ _ _ ring_of_integers_estimate_1
      dedekind_domain_estimate dedekind_comparison_bound general_existence_theorem
      cone_extension_discriminant_bound)
    (dedekind_arithmetic_bound_5 _ _ number_field_polynomial_principle_3
      core_bound_holds)
    (number_field_height_comparison _ core_bound_holds) dedekind_extension_condition_holds_3
    (field_parameter_criterion _ core_bound_holds) number_field_polynomial_bound_12
    number_field_finset_estimate_1

theorem combined_effective_polynomial_bound {B G G₁ G₂ : ℕ → ℕ} (hB : w_arith.polynomial_bound_condition B)
    (hS : w_arith.number_field_absolute_value_condition_33.exists_derivation_adjustment_for_square_bounds G) (h_loc_1647 : w_arith.number_field_absolute_value_condition_33.polynomial_elimination_principle G₂)
    (h_arg_2738 : w_arith.scalar_extension_condition_1.EffectiveForm_1.weighted_valuation_extension_condition_1 G₁) :
    uniform_polynomial_bound_condition_1 (field_extension_growth_bound B G G₁ G₂) := by
  have hM := polynomial_family_estimate_1 polynomial_lifting_theorem G hS
  have blo_104 := polynomial_degree_estimate_2 _ _ hM
  have hL := polynomial_complexity_estimate B _ _ _ _ _ _ hB blo_104 polynomial_comparison_principle
  have hT := polynomial_arithmetic_estimate G₁ G₂ _ _ h_arg_2738 finite_ideal_criterion hM h_loc_1647
  exact witt_polynomial_criterion _ _ hT hL

theorem computable_field_extension_bound {B G G₁ G₂ : ℕ → ℕ} (hB : w_arith.polynomial_bound_condition B)
    (hS : w_arith.number_field_absolute_value_condition_33.exists_derivation_adjustment_for_square_bounds G) (h_loc_1647 : w_arith.number_field_absolute_value_condition_33.polynomial_elimination_principle G₂)
    (h_arg_2738 : w_arith.scalar_extension_condition_1.EffectiveForm_1.weighted_valuation_extension_condition_1 G₁) :
    skolem_positivity_bound_2 (recursive_majorant_1 B G G₁ G₂) :=
  polynomial_bound_condition_15 _ _ _ _ _ _ _ (combined_effective_polynomial_bound hB hS h_loc_1647 h_arg_2738)
    mv_polynomial_condition_holds polynomial_model_condition_1 intermediate_field_condition_holds_5
    specialization_principle_3 prime_field_polynomial_criterion_2
    prime_finite_condition_holds prime_ring_statement effective_number_field_bound
    dedekind_field_statement fueter_polya_condition_holds

theorem effective_bound_of_auxiliary_estimates {B G G₁ G₂ G' M₀ : ℕ → ℕ} (hB : w_arith.polynomial_bound_condition B)
    (hS : w_arith.number_field_absolute_value_condition_33.exists_derivation_adjustment_for_square_bounds G) (h_loc_1647 : w_arith.number_field_absolute_value_condition_33.polynomial_elimination_principle G₂)
    (h_arg_2738 : w_arith.scalar_extension_condition_1.EffectiveForm_1.weighted_valuation_extension_condition_1 G₁) (hθ : polynomial_growth_bounds G' M₀) :
    uniform_matrix_estimate_on_multiples M₀ (generation_degree_bound G' pairing_bound
      (recursive_majorant_1 B G G₁ G₂)) :=
  multivariate_polynomial_condition_holds_1 _ _ _ _ hθ (computable_field_extension_bound hB hS h_loc_1647 h_arg_2738)
    number_field_extension_condition_104 integer_ring_field_criterion

theorem effective_arithmetic_of_polynomial_bounds {B G G₁ G₂ G' M₀ M₂ : ℕ → ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : w_arith.polynomial_bound_condition B) (hS : w_arith.number_field_absolute_value_condition_33.exists_derivation_adjustment_for_square_bounds G)
    (h_loc_1647 : w_arith.number_field_absolute_value_condition_33.polynomial_elimination_principle G₂) (h_arg_2738 : w_arith.scalar_extension_condition_1.EffectiveForm_1.weighted_valuation_extension_condition_1 G₁)
    (hθ : polynomial_growth_bounds G' M₀) (h₁ : degree_bound_compatible M₁ C₁) (h₂ : polynomial_threshold_condition M₂)
    (hd : theta_value_rank_two_factorization) :
    uniform_polynomial_bounds_1 (auxiliary_size_bound_2 M₁ M₂ M₀)
      (composite_degree_bound_1 C₁ (generation_degree_bound G' pairing_bound
        (recursive_majorant_1 B G G₁ G₂))) :=
  number_field_matrix_comparison h₁ h₂ (effective_bound_of_auxiliary_estimates hB hS h_loc_1647 h_arg_2738 hθ) hd

theorem computable_combined_bound_1 {G F : ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} (hG : Computable G)
    (hF : Computable F) (hC : Computable fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => generation_degree_bound G F C x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold generation_degree_bound
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hg : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hn : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hM : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h_loc_3028 : Computable fun x : ℕ × ℕ × ℕ × ℕ => G (x.1 + x.2.2.1) := hG.comp (add.comp hg hM)
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1 :=
    add.comp (add.comp (add.comp h_loc_3028 hg) (mul.comp hg h_loc_3028)) (Computable.const 1)
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => F (G (x.1 + x.2.2.1)) * x.2.2.2 :=
    mul.comp (hF.comp h_loc_3028) hd
  have h_loc_16694 : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      C (G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1)
        (F (G (x.1 + x.2.2.1)) * x.2.2.2) x.2.1 :=
    hC.comp (Computable.pair hN (Computable.pair hD hn))
  exact mul.comp hd h_loc_16694

theorem computable_bounds_of_polynomial_bound_1 (B : ℕ → ℕ) (hB : Computable B) (hC : w_arith.polynomial_bound_condition B)
    {G' M₀ : ℕ → ℕ} (h_loc_16877 : Computable G') (h_arg_11787 : Computable M₀) (hθ : polynomial_growth_bounds G' M₀)
    {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ} (h_arg_13889 : Computable₂ M₁)
    (h_arg_3806 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h_arg_9019 : Computable M₂) (h₁ : degree_bound_compatible M₁ C₁) (h₂ : polynomial_threshold_condition M₂)
    (hd : theta_value_rank_two_factorization) : computable_uniform_polynomial_bounds := by
  obtain ⟨C, tot_100, hS⟩ := skolem_positivity_of_computable_bound B hB hC
  obtain ⟨F, cF, hF⟩ := number_field_extension_computability
  have h₈ := multivariate_polynomial_condition_holds_1 G' M₀ F C hθ hS hF integer_ring_field_criterion
  exact computable_combined_matrix_bound h_arg_13889 h_arg_3806 h_arg_9019 h_arg_11787 (computable_combined_bound_1 h_loc_16877 cF tot_100) h₁ h₂ h₈ hd

end w_arith.AbelianHeights_1
