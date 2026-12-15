import P.ArithmeticBoundOfSpecialization_M76581
import P.PrimePowerWindowVojtaConst_M56021

namespace w_arith.NatBounds.GeneratedCotangent_1

open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.GeneratedCotangent_1

private theorem iterate_jump_add (m n : ℕ) (H : ℕ → ℕ) (b : ℕ) :
    w_arith.V.EffectiveForm_1.jump_1^[m] (w_arith.V.EffectiveForm_1.jump_1^[n] H) b = w_arith.V.EffectiveForm_1.jump_1^[m + n] H b :=
  congrFun (Function.iterate_add_apply w_arith.V.EffectiveForm_1.jump_1 m n H).symm b

private theorem base_bound_prime_power_window : Num_100 (baseBound_1 E.constantZero_1 blockSize_1) :=
  (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).1

private theorem radial_contraction_of_bound {n : ℕ} (G' : ℕ → ℕ) (h : ∀ b, w_arith.V.EffectiveForm_1.jump_1^[3 + n] (baseBound_1 E.constantZero_1 blockSize_1) b ≤ G' b) :
    Pol_100.EquivariantRadialContraction G' :=
  effective_bound_condition_holds (w_arith.V.EffectiveForm_1.jump_1^[n] (baseBound_1 E.constantZero_1 blockSize_1)) G' ⟨base_bound_prime_power_window.prime_power_window_iterate_jump_1 n, fun b => (iterate_jump_add 3 n _ b).trans_le (h b)⟩

theorem stable_lift_family : StableLiftFamily vojtaConst_1 Pol_100.EquivariantRadialContraction :=
  fun G' h => radial_contraction_of_bound (n := 4) G' h

private theorem lift_of_base_bound (G' : ℕ → ℕ) (h : ∀ b, vojtaConst_1 b ≤ G' b) :
    Lift (w_arith.V.EffectiveForm_1.jump_1^[6] (baseBound_1 E.constantZero_1 blockSize_1)) G' :=
  theta_locus_at.lift (i := 0) ⟨base_bound_prime_power_window.prime_power_window_iterate_jump_1 6, fun b => (iterate_jump_add (0 + 1) 6 _ b).trans_le (h b)⟩

theorem stable_lift_family_1 : StableLiftFamily vojtaConst_1 Field.log_height_bound_of_nonvanishing :=
  fun G' h => Field.bounded_polynomial_representation _ G' (lift_of_base_bound G' h) (radial_contraction_of_bound (n := 3) _ fun b => le_of_eq rfl)

theorem stable_lift_family_vojta : StableLiftFamily vojtaConst_1 Field.absolute_height_condition_37 :=
  fun G' h => Field.lifted_local_condition_holds _ G' (lift_of_base_bound G' h) (radial_contraction_of_bound (n := 3) _ fun b => le_of_eq rfl)

theorem theta_locus_jump_bound : theta_locus_at 4 vojtaConst_1 (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1) :=
  ⟨prime_power_window_vojta_const, fun _ => le_rfl⟩

theorem faltings_coset_bound_of_iterated_jump :
    effective_faltings_coset_bounds (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1) (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1)) :=
  arithmetic_bound_of_specialization theta_locus_jump_bound stable_lift_family Field.independent_specialization_holds
    Field.absolute_height_condition_holds_3 (Field.absolute_value_reduction_1 FieldExtensionData.finite_type_field_condition FieldExtensionData.integral_extension_principle)
    stable_lift_family_1 stable_lift_family_vojta w_arith.VojtaEffective_1.uniform_vojta_faltings_bounds

theorem effective_faltings_coset_bound_four_jumps : effective_faltings_coset_bound_1 (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1)) :=
  height_bound_of_uniform_arithmetic_bounds (G' := w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1) theta_locus_jump_bound stable_lift_family
    Field.absolute_height_condition_holds_3 w_arith.VojtaEffective_1.uniform_vojta_faltings_bounds

theorem faltings_coset_bound_computable :
    Computable (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1) ∧ Computable₂ (faltings_coset_bound (w_arith.V.EffectiveForm_1.jump_1^[4] vojtaConst_1)) :=
  ⟨computable_iterated_jump effective_form_bombieri_lang_height w_arith.VojtaEffective_1.computable_vojta_constant_and_bounds.1 4,
    computable_faltings_coset_bound (computable_iterated_jump effective_form_bombieri_lang_height w_arith.VojtaEffective_1.computable_vojta_constant_and_bounds.1 4)⟩

theorem dedekind_arithmetic_condition_holds : log_height_le_weight_discr_of_aeval_ne_zero :=
  dedekind_condition_of_polynomial_bounds _ _ faltings_coset_bound_of_iterated_jump

theorem arithmetic_polynomial_estimate_7 : log_height_discr_bound_of_closed_family :=
  polynomial_criterion_of_coefficient_bound _ effective_faltings_coset_bound_four_jumps

end w_arith.NatBounds.GeneratedCotangent_1
