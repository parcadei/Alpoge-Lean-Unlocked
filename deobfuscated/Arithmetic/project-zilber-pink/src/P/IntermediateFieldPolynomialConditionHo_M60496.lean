module
public import P.ArithmeticPolynomialCondition_M69504

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open KaehlerDifferential

private def adjoin_range_coordinates {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    Fin g → IntermediateField.adjoin k (Set.range x) :=
  fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩

private lemma adjoin_reindexed_coordinates {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    IntermediateField.adjoin k (Set.range (adjoin_range_coordinates (k := k) x)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

private lemma algebraic_independent_reindexed {k K : Type} [Field k] [Field K] [Algebra k K]
    {g : ℕ} {x : Fin g → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent k (adjoin_range_coordinates (k := k) x) :=
  AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range x)).val hx

theorem intermediate_field_polynomial_condition_holds_4 : intermediate_field_polynomial_condition_28 := by
  intro hT hS k K _ _ _ g x hx
  obtain ⟨hB, hsep⟩ := hx
  have hE := hT k (IntermediateField.adjoin k (Set.range x)) g (adjoin_range_coordinates x)
    (algebraic_independent_reindexed hB.1) (adjoin_reindexed_coordinates x)
  exact hS k (IntermediateField.adjoin k (Set.range x)) K g (adjoin_range_coordinates x) hE.1 hE.2

end w_arith.AbelianHeights_1
