import P.ArithmeticHypotheses_M29925
import P.ComputabilityPrinciple_M64258
import P.EffectiveFormBombieriLangHeight_M29224
import P.ExteriorPowerMatrixAction_M63490
import P.DerivationVanishesOnBaseField_M60355
import P.DerivationVanishesOnBaseField_M84208
import P.NumberFieldExtensionProperty_M99271

namespace w_arith.MonotoneChainCompleteness
open w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1

theorem bound_index : WittHomogeneityHypotheses where
  wedge := field_matrix_estimate
  evaluation := number_field_extension_condition_holds
  basis := intermediate_field_condition_holds_1
  exists_relation_nonzero_mod_residue := number_field_extension_property_6
  dual := FieldExtensionData.valuation_compatibility_holds_1
  global_valuation_condition_holds_1 := HeightTransfer_1.arithmetic_field_condition_holds_1
  transfer := HeightTransfer_1.field_absolute_bound_of_lift
  sections := V.Bounded_1.ExplicitInequalities_1.number_field_extension_condition_holds_2
  computable_prime_zero_specialization := effective_form_bombieri_lang_height

theorem explicit_inequalities_of_arithmetic (s : ArithmeticHypotheses) : ExplicitInequalities_1 :=
  explicit_inequalities_of_lifting bound_index s Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.computable_field_condition_holds Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.computability_principle_1

theorem field_computation_bound_le_iterate_ack (g : ℕ) : field_computation_bound_1 g ≤ ack 16 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have exists_auxiliary_scale : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ i b, jump_1^[i] EffectiveHeightBounds.field_computation_bound_1 b ≤ (ack (13 + i))^[5] b := fun i => by
    induction i with
    | zero => exact exists_auxiliary_scale _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact jump_le_iterate_ack (by omega) ih
  rw [Nat.add_comm g]
  exact (all 2 g).trans (iterate_ack_le_succ 15 5 g)

end w_arith.MonotoneChainCompleteness
