import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds Moc_101

theorem computable_reduction_condition_holds : computable_reduction_condition := by
  rintro A ⟨hA, -, loc, free⟩ G' hG'
  have k := w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.bound_index
  have s := w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.polynomial_lifting_principles
  have t := w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.adjoin_height_bounds
  have h₃ := hA.prime_power_window_iterate_jump_1 3
  have pole : number_field_polynomial_log_condition (jump_1^[3] A)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.exists_finsupp_finite_place_exponents s.level _ _ _ _ (window_bound_of_iterated_jump hA 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 (free _ fun _ => le_rfl) (iterated_jump_relation t hA loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, exists_subst_hom_preserving_constant⟩ := (stable_lift_iterate_one (stable_lift_iterate_jump_1 hA loc 3)).at h₃ (0 + 1)
  have top : ∀ b, jump_1 (jump_1^[3] A) b ≤ G' b := fun b => by
    rw [← Function.iterate_succ_apply' jump_1 3 A]
    exact hG' b
  exact t.tower_1 s.mono _ _ (h₃.lift_iterate_of_prime_power_window (0 + 1) fun b => (h₃.iterate_pow_le_jump (by norm_num) b).trans (top b)) la va cf
    le pole exists_subst_hom_preserving_constant

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
