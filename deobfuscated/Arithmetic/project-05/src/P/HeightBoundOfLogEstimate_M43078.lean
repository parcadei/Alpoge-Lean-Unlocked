import P.SharpAbcReduction_M50740
import P.ComputabilityPrinciple_M64258
import P.EffectiveBoundConditionHolds_M35572
import P.EffectiveFormBombieriLangHeight_M29224
import P.ExistsUniformEventualBound_M93424

namespace w_arith.NaturalNumberBounds
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1 w_arith.NumberFieldProjectiveHeights

theorem tendsto_inner_completion_zero : derivation_valuation_condition := integral_family_conditions HeightTransfer_1.arithmetic_field_condition_holds_1 HeightTransfer_1.field_absolute_bound_of_lift V.Bounded_1.ExplicitInequalities_1.number_field_extension_condition_holds_2
  effective_form_bombieri_lang_height computable_field_condition_holds

theorem height_bound_of_log_estimate : weighted_order_bound := sharp_abc_reduction HeightTransfer_1.arithmetic_field_condition_holds_1 HeightTransfer_1.field_absolute_bound_of_lift V.Bounded_1.ExplicitInequalities_1.number_field_extension_condition_holds_2
  effective_form_bombieri_lang_height computability_principle_1

theorem relative_function_field_iff_valuation_patch_cover : number_field_parameter_condition_1 := computable_bound_of_witt_certificate witt_homogeneous_certificate.uniform_bound_of_galois_measure witt_homogeneous_certificate.universal_parameter_estimate VojtaEffective_1.Closed_1.coefficient_bounds_of_faltings_coset_bound

theorem weierstrass_scale_le_ack (g : ℕ) : weierstrass_scale g ≤ ack 15 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have mono := ack_mono_right 13
  have exists_auxiliary_scale : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  rw [Nat.add_comm]
  exact (jump_le_iterate_ack (G := field_computation_bound_1) (m := 13) (by norm_num) (exists_auxiliary_scale _ mono step) g).trans (iterate_ack_le_succ 14 5 g)

end w_arith.NaturalNumberBounds
