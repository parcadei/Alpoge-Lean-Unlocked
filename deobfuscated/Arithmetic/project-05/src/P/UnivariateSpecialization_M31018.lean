module
public import P.UnivariateSpecializationCondition_M85885

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

theorem univariate_specialization : univariate_specialization_condition := by
  intro p _ K _ _ n α β _ _ den num c hden hnum
  refine ⟨fun l => rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l), fun l => ?_, fun l => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inl : α → α ⊕ β) den).trans hden
      have h2 : (X (Sum.inr l) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ 1 :=
        (totalDegree_X _).le
      omega
    · exact (totalDegree_rename_le (Sum.inl : α → α ⊕ β) (num l)).trans ((hnum l).trans (Nat.le_succ c))
  · simp only [rel, witt_vector_mv_polynomial_eval, map_sub, map_mul, coe_eval₂Hom, eval₂_rename, eval₂_X]
    rfl

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
