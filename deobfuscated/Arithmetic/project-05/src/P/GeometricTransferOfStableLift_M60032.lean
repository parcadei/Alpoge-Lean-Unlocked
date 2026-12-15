module
public import P.JumpLiftOfPrimePowerWindow_M10404
public import P.NormRootLeOfEvalCoeffBounds_M90253
public import P.PrimePowerWindowBounds_M51827
public import P.EffectiveFormBoundMono_M78690
public import P.PrimeIdealSubfieldCriterion_M36263
public import P.ParameterRatioFormula_M04237
public import P.PrimeIdealConditionHolds_M57748
public import P.ExteriorPowerMatrixAction_M63490
public import P.DerivationVanishesOnBaseField_M60355
public import P.AevalScaledAlgebraMapOfHomogeneous_M76393
public import P.FormalSeriesRelationAeval_M86323
public import P.AevalScaledAlgebraMapOfHomogeneous_M94541
public import P.NumberFieldExtensionProperty_M99271
public import P.ParameterCoordinateEqCast_M70008
public import P.FieldModuleCondition_M69953
public import P.DerivationVanishesOnBaseField_M84208
public import P.EvalHomogeneousMul_M28402
public import P.MultivariateNumberFieldEstimate_M66727
public import P.NumberFieldExtensionConditionHolds_M08800
public import P.KerResidueMapEqMaximalIdeal_M40258
public import P.EffectiveFormBombieriLangHeight_M29224
public import P.AlgOfSizeMono_M20872
public import P.EffectiveFormBoundMono_M99913
public import P.ParameterRatioFormula_M32822
public import P.MapGermIdealEq_M05858
public import P.IntermediateFieldGeometricCriterion_M25007
public import P.FractionFieldLocalizationAtPrime_M46560

@[expose] public section

namespace w_arith.V.SchemeSetting_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem geometric_transfer_of_stable_lift {G : ℕ → ℕ} (h₀ : Num_100 G) (exists_bihomogeneous_coordinates : StableLiftFamily G Pol_100.EquivariantRadialContraction) :
    (log_derivative_unit_det_criterion.coset_valuation_error_bound (jump_1^[3] G) → coset_uniform_error_bound (jump_1 (jump_1^[3] G))) ∧
      (log_derivative_unit_det_criterion.linear_valuation_error_bound (jump_1^[3] G) → uniform_error_bound_linear_in_level (jump_1 (jump_1^[3] G))) := by
  have top := exists_bihomogeneous_coordinates _ (h₀.iterate_jump_le_add 0 3)
  have three : jump_1^[0 + 3] G = jump_1 (jump_1^[2] G) := Function.iterate_succ_apply' jump_1 2 G
  have both := jump_polynomial_and_field_bounds number_field_intermediate_field_condition dedekind_intermediate_field_property (h₀.prime_power_window_iterate_jump_1 2)
  rw [← three] at both
  exact number_field_geometry_criterion number_field_extension_condition_holds (arithmetic_extension_property geometric_polynomial_estimate)
    (intermediate_field_degree_condition_holds_1 (prime_ideal_subfield_criterion number_field_subextension_bound_2 prime_ideal_condition_holds_1) number_field_extension_condition_holds_16
      (number_field_embedding_condition_holds (intermediate_field_geometric_criterion differential_linear_independence_3
        scheme_field_condition_holds field_matrix_estimate)))
    _ _ (jump_lift_of_prime_power_window (h₀.prime_power_window_iterate_jump_1 3)) top both.1 both.2

theorem computable_of_explicit_inequalities (w : computable_field_condition) (e : computable_field_condition_1) (h : log_derivative_unit_det_criterion.ExplicitInequalities_1) : arithmetic_geometry_condition_22 := by
  have a := geometric_transfer_of_stable_lift w.1 fun _ h => (w.2.2 _ h).stable_lift_resolution_of_section_frames.1
  have b := geometric_transfer_of_stable_lift e.1 fun _ h => (e.2.2 _ h).weak.stable_lift_resolution_of_section_frames.1
  unfold log_derivative_unit_det_criterion.ExplicitInequalities_1 log_derivative_unit_det_criterion.valuation_growth_function log_derivative_unit_det_criterion.valuation_growth_bound_1 at h
  unfold arithmetic_geometry_condition_22 valuation_growth_bound_jump geometric_degree_bound_2 log_derivative_unit_det_criterion.valuation_growth_function log_derivative_unit_det_criterion.valuation_growth_bound_1
  exact ⟨⟨effective_form_bombieri_lang_height _ h.2.1, b.1 h.2.2.1⟩, effective_form_bombieri_lang_height _ h.1.1, a.2 h.1.2.2.1⟩

theorem ideal_bound_of_computable (h : arithmetic_geometry_condition_22) : arithmetic_scheme_condition :=
  arithmetic_geometry_bound (geometric_intermediate_field_estimate (number_field_specialization_condition_holds_2 number_field_extension_property_6
    intermediate_extension_height_bound field_module_condition_2 intermediate_field_condition_holds_1 geometric_polynomial_estimate ring_of_integers_extension_bound
    multivariate_number_field_estimate) field_module_condition_2 prime_ideal_condition_holds_1 number_field_extension_condition_holds_16
    scheme_field_condition_holds) _ h.1.2

end w_arith.V.SchemeSetting_1
