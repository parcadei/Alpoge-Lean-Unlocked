module
public import P.InvariantSiegelFamily_M34407
public import P.CoordinateMinor_M82343
public import P.AdmissibleMultiIndex_M34581

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open MvPolynomial Module AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

open Classical in
def indexed_coordinate (W : ι → C) (i : ι) : C := if W i = 0 then 1 else W i

theorem indexed_coordinate_ne_zero_1 (W : ι → C) (i : ι) : indexed_coordinate W i ≠ 0 := by
  unfold indexed_coordinate
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem indexed_coordinate_mem_generators (W : ι → C) (i : ι) : indexed_coordinate W i ∈ gen W := by
  unfold indexed_coordinate
  split_ifs
  · exact one_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

def extend_finite_family (W : ι → C) : Fin (Fintype.card ι + 1) → C :=
  Fin.cons 1 fun b => indexed_coordinate W ((Fintype.equivFin ι).symm b)

theorem extend_family_mem_gen (W : ι → C) (b : Fin (Fintype.card ι + 1)) : extend_finite_family W b ∈ gen W := by
  induction b using Fin.cases with
  | zero => simp [extend_finite_family]
  | succ b => simpa [extend_finite_family] using indexed_coordinate_mem_generators W _

theorem adjoin_extended_family_eq (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (extend_finite_family W)) = gen W := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨b, rfl⟩
    exact extend_family_mem_gen W b
  · rintro _ ⟨i, rfl⟩
    by_cases hi : W i = 0
    · rw [hi]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ ⟨(Fintype.equivFin ι i).succ, ?_⟩
      simp [extend_finite_family, indexed_coordinate, hi]

def exists_embedding_tensor_retraction (W : ι → C) (b : Fin (Fintype.card ι + 1)) : gen W := ⟨extend_finite_family W b, extend_family_mem_gen W b⟩

theorem adjoin_generators_eq_top (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (exists_embedding_tensor_retraction W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (adjoin_extended_family_eq W).symm ▸ z.2
  obtain ⟨z', hz', h_loc_20426⟩ := hz
  exact (Subtype.ext h_loc_20426 : z' = z) ▸ hz'

def pair_of_derivation_basis (W : ι → C) {n : ℕ} (aev_100 : Basis (Fin n) (gen W) (Derivation ℚ (gen W) (gen W))) : Pair where
  K := gen W
  M := Fintype.card ι
  x := exists_embedding_tensor_retraction W
  x_zero := Subtype.ext (by simp [exists_embedding_tensor_retraction, extend_finite_family])
  x_ne b h := by
    have h' : extend_finite_family W b = 0 := congrArg Subtype.val h
    induction b using Fin.cases with
    | zero => simp [extend_finite_family] at h'
    | succ b => exact indexed_coordinate_ne_zero_1 W _ (by simpa [extend_finite_family] using h')
  integral_comparison_eq := adjoin_generators_eq_top W
  n := n
  aev_100 := aev_100
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def height_index_map (T₀ : Finset ι) (s : Fin T₀.card) : Fin (Fintype.card ι + 1) :=
  (Fintype.equivFin ι (T₀.equivFin.symm s : ι)).succ

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
