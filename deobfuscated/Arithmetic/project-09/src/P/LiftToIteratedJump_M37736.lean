module
public import P.FieldCompatibilityCondition_M34928
public import P.Jump_M35996
public import P.LogHeightIntLeOfAbsLe_M59062
public import P.EffectiveFormBoundMono_M94150

public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

namespace number_field_polynomial_sequence_bound

theorem lift_to_iterated_jump {G : ℕ → ℕ} (hG : Num_100 G) : Lift G (jump_1^[7] G) := by
  refine ⟨hG, fun b => ?_⟩
  have h := hG.iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG.iterate_jump_le_add 1 6 b)

theorem successive_jump_iterate_bound {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) :
    (jump_1^[7] G)^[99] b ≤ jump_1^[8] G b := by
  have h := (hG.prime_power_window_iterate_jump_1 7).iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' jump_1 7 G]

end number_field_polynomial_sequence_bound

open number_field_polynomial_sequence_bound in
theorem embedding_condition_of_field_condition (all : coset_sequence_bound) : number_field_polynomial_sequence_bound := by
  intro G hG hc G' hG'
  exact GeometricAuxiliaryHypotheses.polynomial_height_condition_of_coset_bounds (jump_1^[7] G) G'
    ⟨hG.prime_power_window_iterate_jump_1 7, fun b => (successive_jump_iterate_bound hG b).trans (hG' b)⟩
    (effective_faltings_coset_bound_holds G _ (lift_to_iterated_jump hG)) (all G hG hc _ fun _ => le_rfl).1

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
