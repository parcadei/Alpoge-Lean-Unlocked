import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

namespace computable_encoding_condition

theorem iterate_jump_le_next_jump {A : ℕ → ℕ} (hA : Num_100 A) (b : ℕ) :
    (jump_1^[9] A)^[99] b ≤ jump_1^[10] A b := by
  have h := (hA.prime_power_window_iterate_jump_1 9).iterate_pow_le_jump (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' jump_1 9 A]

end computable_encoding_condition

open computable_encoding_condition in
theorem computable_encoding_of_general_bound (all : computability_condition_19) : computable_encoding_condition := by
  intro A hA G' hG'
  have hK : ∀ b, A b ≤ jump_1^[9] A b := fun b => by
    simpa using hA.1.iterate_jump_le_add 0 9 b
  exact w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.adjoin_height_bounds.quot (jump_1^[9] A) G'
    ⟨hA.1.prime_power_window_iterate_jump_1 9, fun b => (iterate_jump_le_next_jump hA.1 b).trans (hG' b)⟩
    (hA.2.1 _ hK).stable_lift_resolution_of_section_frames.2.2.1 (all A hA _ fun _ => le_rfl).1

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
