import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation

theorem computational_reduction : effective_enumeration_condition_1 := by
  intro A hA G' hG
  obtain ⟨h, -, loc, free⟩ := hA
  have l := loc _ fun _ => le_rfl
  have top : ∀ b, (jump_1^[3] A)^[99 ^ (0 + 1)] b ≤ G' b := fun b => by
    refine ((h.prime_power_window_iterate_jump_1 3).iterate_pow_le_jump (by norm_num) b).trans ?_
    have := hG b
    rwa [Function.iterate_succ_apply'] at this
  exact adjoin_height_bounds.pole polynomial_lifting_principles.mono bound_index.ext bound_index.exists_finsupp_finite_place_exponents polynomial_lifting_principles.level _ _ _ _ (window_bound_of_iterated_jump h 0 top)
    l.1.1 l.2.1 (free _ fun _ => le_rfl) (iterated_jump_relation adjoin_height_bounds h loc)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
