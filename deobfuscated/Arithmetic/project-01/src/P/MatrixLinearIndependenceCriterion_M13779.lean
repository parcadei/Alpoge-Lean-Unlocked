module
public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

theorem matrix_linear_independence_criterion : polynomial_embedding_condition_2 := by
  intro S κ L _ _ _ _ v wed_100
  set A : Matrix L κ S := Matrix.of fun l j => v j l
  have hcol : LinearIndependent S A.col := wed_100
  have hlo_136 : Submodule.span S (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol, Module.finrank_fintype_fun_eq_card]
  obtain ⟨ι, a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' S A.row
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  let b : Module.Basis ι S (κ → S) := Module.Basis.mk hli (by rw [commuting_matrix_polynomial_relation, hlo_136])
  let e : κ ≃ ι := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_fintype_fun_eq_card (R := S), Module.finrank_eq_card_basis b]
  refine ⟨a ∘ e, (Matrix.isUnit_iff_isUnit_det _).mp ?_ |>.ne_zero⟩
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective)

end w_arith.AbelianHeights_1.valuation_level_condition
