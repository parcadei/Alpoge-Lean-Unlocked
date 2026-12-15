import P.ArithmeticVectorSubgroup_M13966

namespace w_arith.FixedDegree_1
open Module Matrix

namespace exists_nonsingular_row_minor

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem span_rows_eq_top_of_injective (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end exists_nonsingular_row_minor

open exists_nonsingular_row_minor in
theorem exists_invertible_row_minor : exists_nonsingular_row_minor := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, hlo_136, hli⟩ := exists_linearIndependent' L M.row
  rw [span_rows_eq_top_of_injective M h] at hlo_136
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli hlo_136.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end w_arith.FixedDegree_1
