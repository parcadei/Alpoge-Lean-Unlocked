import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.Moc_101 w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation

namespace is_computable

theorem nested_jump_le {A G' : ℕ → ℕ} (hG' : ∀ b, jump_1^[8] A b ≤ G' b) (b : ℕ) :
    jump_1^[4] (jump_1^[4] A) b ≤ G' b := by
  rw [← Function.iterate_add_apply]
  exact hG' b

theorem stable_lift_of_finite_log_bound {G : ℕ → ℕ} (h : Num_100 G) (loc : StableLiftFamily G Local_1) (tower_1 : finite_set_log_bound G) :
    StableLiftFamily (jump_1^[4] G) height_discriminant_specialization_criterion := fun G' hG' => by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, cartan_sum_bracket_generators, -⟩ := loc _ fun _ => le_rfl
  have top : ∀ b, (jump_1^[3] G)^[99 ^ (0 + 1)] b ≤ G' b := fun b =>
    ((h.prime_power_window_iterate_jump_1 3).iterate_pow_le_jump (by norm_num) b).trans (by
      rw [← Function.iterate_succ_apply' jump_1 3 G]
      exact hG' b)
  exact adjoin_height_bounds.minimal_polynomial_condition_11 polynomial_lifting_principles.mono adjoin_height_bounds.base adjoin_height_bounds.minpoly bound_index.tangent _ _ _ _
    (window_bound_of_iterated_jump h 0 top) la ta cartan_sum_bracket_generators tower_1 (iterated_jump_relation adjoin_height_bounds h loc)

end is_computable

theorem computable_of_tower (tower_1 : computable_reduction_condition) : is_computable := fun A base G' hG' => by
  have hA : Num_100 A := base.1
  have loc : StableLiftFamily (jump_1^[4] A) Local_1 := stable_lift_iterate_jump_1 hA base.2.2.1 4
  exact is_computable.stable_lift_of_finite_log_bound (hA.prime_power_window_iterate_jump_1 4) loc (tower_1 A base _ fun _ => le_rfl) G'
    (is_computable.nested_jump_le hG')

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
