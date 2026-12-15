import P.IsComputable_M56867
import P.BoundIndex_M76392
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds exponential_integrability_inequality

namespace intermediate_field_indexed_growth

private theorem local_of_positive_iterate {A : ℕ → ℕ} (hA : uniform_growth_bound_1 A) {n : ℕ} (hn : 0 < n) : Local_1 A^[n] :=
  hA.2.2.1 _ fun _ => hA.1.iterate_le_size_add_mul (i := 1) hn le_rfl

end intermediate_field_indexed_growth

open intermediate_field_indexed_growth in
theorem computability_criterion_3 : intermediate_field_indexed_growth := by
  intro A hA G' hG'
  have hG := hA.1
  have ke : exists_bounded_height_kernel_vector A^[99 ^ 1] :=
    AlgebraicComputation.polynomial_lifting_principles.kernel _ _ (hG.lift_iterate_of_prime_power_window 0 fun _ => le_rfl) (local_of_positive_iterate hA (by positivity)).1.2.2.1
  have eval_append_rename_right : field_descent_hypothesis_1 A^[99 ^ 2] :=
    AlgebraicComputation.polynomial_lifting_principles.relative _ _ (hG.lift_iterate_of_prime_power_window 1 fun _ => le_rfl) ke
  exact AlgebraicComputation.polynomial_lifting_principles.push AlgebraicComputation.bound_index.projection_mul_transport_absorb AlgebraicComputation.bound_index.expansion _ _
    (hG.lift_iterate_of_prime_power_window 2 fun b => (hG.iterate_pow_le_jump (i := 3) (by norm_num) b).trans (hG' b))
    (local_of_positive_iterate hA (by positivity)).1.1 (local_of_positive_iterate hA (by positivity)).2.1 eval_append_rename_right

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
