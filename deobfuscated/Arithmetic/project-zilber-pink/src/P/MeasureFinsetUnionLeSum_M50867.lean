module

public import P.BasisCoordinatesModAdd_M84343

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.ResidueLevelMaps
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ResidueSet

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem measure_finset_union_le_sum {κ : Type} [Fintype κ] (A : κ → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ j, A j ω) ≤ ∑ j, thi_100 (A j) := by
  unfold thi_100
  have e : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_iUnion_fintype_le _

end com_125.Field.ResidueLevelMaps
