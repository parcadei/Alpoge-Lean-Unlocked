module
public import P.RootTranslationCondition_M64109

public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

private lemma det_eq_zero_of_minors_eq_zero {A η : Type} [CommRing A] [Fintype η]
    [DecidableEq η] :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) A) (j : η → Fin n), Function.Injective j →
      (∀ ρ : η → Fin n, (M.submatrix ρ j).det = 0) → M.det = 0 := by
  intro n
  induction n with
  | zero =>
    intro M j hj hM
    exact (Matrix.det_submatrix_equiv_self (.ofBijective j ⟨hj, fun c => c.elim0⟩) M).symm.trans
      (hM j)
  | succ m ih =>
    intro M j hj hM
    by_cases hs : Function.Surjective j
    · exact (Matrix.det_submatrix_equiv_self (.ofBijective j ⟨hj, hs⟩) M).symm.trans (hM j)
    obtain ⟨c, hc⟩ := not_forall.mp hs
    have eva_108 (e : η) : j e ≠ c := fun h => hc ⟨e, h⟩
    choose j' hj' using fun e => Fin.exists_succAbove_eq (eva_108 e)
    have hinj : Function.Injective j' := fun e e' h => hj (by rw [← hj' e, ← hj' e', h])
    rw [Matrix.det_succ_column M c]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ih _ j' hinj fun ρ => ?_, mul_zero]
    simpa [Matrix.submatrix_submatrix, Function.comp_def, hj'] using hM (i.succAbove ∘ ρ)

theorem finite_matrix_criterion_6 : det_eq_zero_of_fixed_column_minors_eq_zero := by
  intro A κ η _ _ _ _ _ j M hM
  let e := Fintype.equivFin κ
  rw [← Matrix.det_submatrix_equiv_self e.symm M]
  refine det_eq_zero_of_minors_eq_zero _ _ (e ∘ j) (e.injective.comp j.injective) fun ρ => ?_
  simpa [Matrix.submatrix_submatrix, Function.comp_def] using hM (e.symm ∘ ρ)

end w_arith.AbelianHeights_1.valuation_level_condition
