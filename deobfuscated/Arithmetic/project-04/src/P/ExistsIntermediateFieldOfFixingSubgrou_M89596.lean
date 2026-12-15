module
public import P.IsScalarMatrix_M39924

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem exists_intermediate_field_of_fixing_subgroup {F : Type} [Field F] [CharZero F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hS : E.fixingSubgroup ≤ S) :
    ∃ F' : IntermediateField F (AlgebraicClosure F), FiniteDimensional F F' ∧
      finrank F F' ≤ S.index ∧ F'.fixingSubgroup ≤ S := by
  have h_loc_7408 : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono hS E.fixingSubgroup_isOpen
  have h_loc_23556 : (IntermediateField.fixedField S).fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, S.isClosed_of_isOpen h_loc_7408⟩
  have hfin : finrank F (IntermediateField.fixedField S) = S.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, h_loc_23556]
  have h_ne_zero_898 : E.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have h_ne_zero_261 : S.index ≠ 0 := fun h0 =>
    h_ne_zero_898 (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hS))
  have : FiniteDimensional F (IntermediateField.fixedField S) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.pos_of_ne_zero h_ne_zero_261)
  exact ⟨IntermediateField.fixedField S, this, hfin.le, h_loc_23556.le⟩

end Corollaries_1.SubspaceDegree
