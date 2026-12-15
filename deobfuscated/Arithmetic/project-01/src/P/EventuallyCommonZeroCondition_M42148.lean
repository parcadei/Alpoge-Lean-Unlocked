import P.WeightedIrreducibilityBounds_M10298
import P.IsIntegralOfPrimeLocalTests_M26754
set_option autoImplicit false

namespace CanonicalHeights_1.P
theorem eventually_common_zero_condition : CanonicalHeights_1.irreducibility_number_field_prime_condition := by
  intro v r r' A A' S T l l' α α' d d' t analytic_at_of_local_condition h h' α0 b
  have n : ∀ (B : Matrix (Fin r) (Fin r) Q) i j, v (B i j) ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (B i) := fun B i j => le_ciSup (f := fun j => v (B i j)) (Finite.bddAbove_range _) j
  by_cases u : IsNonarchimedean v
  · exact embedded_point_condition.prime_specialization_of_uniformizer v (w := fun _ => 1) (fun _ => zero_le_one) (embedded_point_condition.nonarchimedean_sum_le_one_mul v u) (fun _ => by rw [wt, if_pos u, one_pow, mul_one]) (n A) (n A') d d' t analytic_at_of_local_condition h h' α0 b
  · exact embedded_point_condition.prime_specialization_of_uniformizer v (w := fun m => m) (fun _ => Nat.cast_nonneg _) (embedded_point_condition.auxiliary_quartic_bounds v) (fun q => by
      rw [wt, if_neg u]
      exact_mod_cast embedded_point_condition.exists_exponential_counting_parameters q) (n A) (n A') d d' t analytic_at_of_local_condition h h' α0 b
end CanonicalHeights_1.P
