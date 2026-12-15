import P.FlatBoundOfSurjectiveTests_M80078
import P.SumProdDivPow_M45668
import P.EffectiveFormBoundMono_M42441
import P.NumberFieldValuationConditionHolds_M28132
import P.ExistsPolynomialOfIndependentRatios_M54371
import P.EffectiveFormBoundMono_M44383
import P.LogHeightCoordinateLe_M23819
import P.ExceptionalMono_M91683
import P.BombieriLangHeightOfValuation_M53690
import P.ComputabilityPrinciple_M64258
import P.GeometricTransferOfStableLift_M60032

namespace w_arith.MinimalPolynomialBounds
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.log_derivative_unit_det_criterion w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1

theorem bound_index : log_derivative_unit_det_criterion.WittHomogeneityHypotheses where
  pole := FieldExtensionData.absolute_value_valuation_condition_holds_3
  dual := FieldExtensionData.valuation_compatibility_holds_1
  ext := FieldExtensionData.integral_extension_principle
  global_valuation_condition_holds_1 := HeightTransfer_1.arithmetic_field_condition_holds_1
  root := HeightTransfer_1.absolute_value_comparison_of_theta_locus
  minpoly := HeightTransfer_1.archimedean_bound_holds_1
  factor := HeightTransfer_1.number_field_abs_estimate_1
  is_algebraic_of_is_integral_adjoin := HeightTransfer_1.number_field_abs_comparison bombieri_lang_height_hypothesis.valuation_polynomial_spec bombieri_lang_height_hypothesis.valued_field_criterion_3 bombieri_lang_height_hypothesis.invariant_complex_weight
  computable_prime_zero_specialization := effective_form_bombieri_lang_height

theorem iterate_jump_le_ack_2 (i g : ℕ) : jump_1^[i] field_computation_bound_1 g ≤ ack (14 + i) (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have exists_auxiliary_scale : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ b, jump_1^[i] field_computation_bound_1 b ≤ (ack (13 + i))^[5] b := by
    induction i with
    | zero => exact exists_auxiliary_scale _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact jump_le_iterate_ack (by omega) ih
  rw [Nat.add_comm g, show 14 + i = 13 + i + 1 by omega]
  exact (all g).trans (iterate_ack_le_succ _ 5 g)

theorem valuation_bound_le_ackermann (g : ℕ) : valuation_growth_function g ≤ ack 17 (g + 5) := iterate_jump_le_ack_2 3 g

theorem geometric_bound_le_ackermann (g : ℕ) : geometric_degree_bound_2 g ≤ ack 18 (g + 5) := by
  have h := iterate_jump_le_ack_2 (3 + 1) g
  rw [Function.iterate_succ_apply'] at h
  exact h

open NumberFieldProjectiveHeights in
theorem explicit_inequalities_and_arithmetic_geometry (s : ModelLiftingPrinciples) : log_derivative_unit_det_criterion.ExplicitInequalities_1 ∧ arithmetic_geometry_condition_22 :=
  have l := flat_bound_of_surjective_tests HeightTransfer_1.arithmetic_field_condition_holds_1 HeightTransfer_1.field_absolute_bound_of_lift V.Bounded_1.ExplicitInequalities_1.number_field_extension_condition_holds_2 effective_form_bombieri_lang_height
    bombieri_lang_height_bound_holds_1 bombieri_lang_height_condition_holds_2 number_field_valuation_condition_holds_5 number_field_mv_polynomial_property local_valuation_bound_holds_3 continuous_derivative_1 height_comparison_condition_holds_2
  have h := explicit_inequalities_of_lifting bound_index s (l.1 computable_field_condition_holds) (l.2 computability_principle_1) computable_field_condition_holds computability_principle_1
  ⟨h, computable_of_explicit_inequalities computable_field_condition_holds computability_principle_1 h⟩

theorem abc_height_bounds (h : log_derivative_unit_det_criterion.ExplicitInequalities_1) : AbcStatement_1.parameter_fiber_height_bound_condition ∧ AbcStatement_1.chart_fiber_height_condition ∧ AbcStatement_1.coordinate_log_height_of_independent_ratios :=
  ⟨bombieri_lang_height_of_valuation _ h.1.2.2.1, bombieri_lang_condition_of_valuation _ h.2.2.1, logarithmic_height_of_valuation _ h.1.2.2.2⟩

end w_arith.MinimalPolynomialBounds
