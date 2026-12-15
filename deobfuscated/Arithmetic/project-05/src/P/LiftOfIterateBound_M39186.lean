module
public import P.FieldCompatibilityCondition_M34928
public import P.EffectiveFormBoundMono_M89736
public import P.EffectiveFormBoundMono_M84519
public import P.LogHeightIntLeOfAbsLe_M59062

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

namespace arithmetic_polynomial_sequence_bound

theorem lift_iterate_jump {G : ℕ → ℕ} (hG : Num_100 G) (i : ℕ) : Lift (jump_1^[i] G) (jump_1^[i + 1] G) := by
  refine ⟨hG.prime_power_window_iterate_jump_1 i, fun b => ?_⟩
  have h : (jump_1^[i] G)^[99] b ≤ jump_1 (jump_1^[i] G) b := by
    simpa using (hG.prime_power_window_iterate_jump_1 i).iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [Function.iterate_succ_apply' jump_1 i G]
  exact h

theorem lift_of_iterate_bound {G G' : ℕ → ℕ} (hG : Num_100 G) (i : ℕ) (h : ∀ b, jump_1^[i + 1] G b ≤ G' b) :
    Lift (jump_1^[i] G) G' :=
  ⟨hG.prime_power_window_iterate_jump_1 i, fun b => ((lift_iterate_jump hG i).2 b).trans (h b)⟩

end arithmetic_polynomial_sequence_bound

open arithmetic_polynomial_sequence_bound in
theorem field_algebra_condition_of_size (size : field_compatibility_condition_1) (all : coset_sequence_bound) : arithmetic_polynomial_sequence_bound := by
  intro G hG hC G' hG'
  have hS : ∀ i, Pol_100.EquivariantRadialContraction (jump_1^[i + 3] G) := fun i =>
    size G hG hC _ fun b => by simpa [Nat.add_comm] using hG.iterate_jump_le_add 3 i b
  have hQ : quot_of_size_height_bound (jump_1^[6] G) := effective_faltings_coset_bound_holds _ _ (lift_iterate_jump hG 5)
  have hR : Field.sized_number_field_absolute_value_condition (jump_1^[7] G) :=
    Field.lift_radial_finite_bound _ _ (lift_iterate_jump hG 6) (hS 3) hQ
  exact GeometricAuxiliaryHypotheses.radial_polynomial_lifting _ _ (lift_of_iterate_bound hG 7 hG') (hS 4) hR (all G hG hC _ fun _ => le_rfl).1

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
