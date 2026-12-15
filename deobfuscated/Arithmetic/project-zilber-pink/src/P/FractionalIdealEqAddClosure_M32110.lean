import Mathlib

namespace Deduction_1.graded_family_bound_2.reindexed_weighted_element

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem fractional_ideal_eq_add_closure (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {ι : Type*}
    (e : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) ≃ ι) :
    ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).toAddSubgroup =
      AddSubgroup.closure (Set.range ((NumberField.basisOfFractionalIdeal K I).reindex e)) := by
  ext x
  rw [Module.Basis.range_reindex, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_toAddSubgroup, NumberField.mem_span_basisOfFractionalIdeal]
  rfl

private noncomputable def ideal_basis_index_equiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃
      Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
      NumberField.fractionalIdeal_rank])

theorem fractional_ideal_index_norm (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (h_le_1348 : M ≤ Λ) :
    ((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
        (Λ : Submodule (𝓞 K) K).toAddSubgroup).FiniteIndex ∧
      FractionalIdeal.absNorm M = (Nat.card (↥(Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
        (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
          (Λ : Submodule (𝓞 K) K).toAddSubgroup) : ℚ) * FractionalIdeal.absNorm Λ := by
  classical
  set h_loc_22013 := Units.mk0 Λ hΛ with h_arg_8694
  set block_upper_half_plane_matrix := Units.mk0 M hM with hIM
  set h_loc_956 := (NumberField.basisOfFractionalIdeal K h_loc_22013).reindex (ideal_basis_index_equiv h_loc_22013).symm
  set bM := (NumberField.basisOfFractionalIdeal K block_upper_half_plane_matrix).reindex (ideal_basis_index_equiv block_upper_half_plane_matrix).symm
  have h_loc_5564 : |(NumberField.integralBasis K).det h_loc_956| = FractionalIdeal.absNorm Λ :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K h_loc_22013 (ideal_basis_index_equiv h_loc_22013)
  have hNM : |(NumberField.integralBasis K).det bM| = FractionalIdeal.absNorm M :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K block_upper_half_plane_matrix (ideal_basis_index_equiv block_upper_half_plane_matrix)
  have hrel : (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
      (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) = |h_loc_956.det bM| :=
    AddSubgroup.relIndex_eq_abs_det _ _ (fun x hx => h_le_1348 hx) bM h_loc_956
      (fractional_ideal_eq_add_closure block_upper_half_plane_matrix _) (fractional_ideal_eq_add_closure h_loc_22013 _)
  have hmul : FractionalIdeal.absNorm M =
      (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
        (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) * FractionalIdeal.absNorm Λ := by
    rw [hrel, ← h_loc_5564, ← hNM, ← Module.Basis.det_mul_det _ h_loc_956 bM, abs_mul, mul_comm]
  have first_period_eq : FractionalIdeal.absNorm M ≠ 0 := by
    rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact hM
  refine ⟨?_, hmul⟩
  rw [AddSubgroup.finiteIndex_iff]
  intro h0
  apply first_period_eq
  rw [hmul]
  change (((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
    (Λ : Submodule (𝓞 K) K).toAddSubgroup).index : ℚ) * _ = 0
  rw [h0]; simp

end Deduction_1.graded_family_bound_2.reindexed_weighted_element
