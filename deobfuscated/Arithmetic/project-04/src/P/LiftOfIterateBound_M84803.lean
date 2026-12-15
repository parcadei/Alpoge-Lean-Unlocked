module
public import P.FieldCompatibilityCondition_M34928
public import P.EffectiveFormBoundMono_M01699
public import P.ResidueCongrMul_M37274
public import P.LogHeightCoeffBound_M90854
public import P.BoundedFinsetProd_M10165
public import P.LogHeightIntLeOfAbsLe_M59062
public import P.Jump_M35996

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.Bounded_1.ExplicitInequalities_1

namespace is_field_condition

theorem lift_of_iterate_bound {G H : ℕ → ℕ} (hG : Num_100 G) (j : ℕ) (hH : ∀ b, jump_1^[j + 1] G b ≤ H b) :
    Lift (jump_1^[j] G) H := by
  refine ⟨hG.prime_power_window_iterate_jump_1 j, fun b => ?_⟩
  have h := (hG.prime_power_window_iterate_jump_1 j).iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [pow_one] at h
  rw [Function.iterate_succ_apply'] at hH
  exact h.trans (hH b)

end is_field_condition

open is_field_condition in
theorem field_condition_of_size (size : field_compatibility_condition_1) (all : coset_sequence_bound) : is_field_condition := by
  intro G hG hC G' hG'
  have h_loc_593 : Pol_100.EquivariantRadialContraction (jump_1^[5] G) := size G hG hC _ fun b => hG.iterate_jump_le_add 3 2 b
  have h_loc_4823 : Pol_100.EquivariantRadialContraction (jump_1^[6] G) := size G hG hC _ fun b => hG.iterate_jump_le_add 3 3 b
  have point : Field.log_height_bound_of_nonvanishing (jump_1^[6] G) := Field.bounded_polynomial_representation _ _ (lift_of_iterate_bound hG 5 fun _ => le_rfl) h_loc_593
  have quot : quot_of_size_height_bound (jump_1^[5] G) := effective_faltings_coset_bound_holds _ _ (lift_of_iterate_bound hG 4 fun _ => le_rfl)
  have root : Lang_1.specialized_root_height_bound (jump_1^[6] G) := number_field_extension_condition_holds_13 _ _ (lift_of_iterate_bound hG 5 fun _ => le_rfl) quot
  have sections : Lang_1.prime_power_specialization_condition (jump_1^[7] G) :=
    number_field_extension_condition_holds_2 _ _ (lift_of_iterate_bound hG 6 fun _ => le_rfl) h_loc_4823 point root
  have height_bound_of_error_estimate : bombieri_lang_height_bound_4 (jump_1^[7] G) (faltings_coset_bound (jump_1^[7] G)) := (all G hG hC _ fun _ => le_rfl).2.2.2.2.2
  exact uniform_exponent_degree_bounds_of_lift _ _ (lift_of_iterate_bound hG 7 hG') sections height_bound_of_error_estimate

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
