import P.HilbertGrowthAndCardBound_M55593

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
open Ari_102 NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace degree_bot_and_top_eq_zero

variable (A : MaskedCoefficientBounds)

private theorem equiv_matrix_mul_symm {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexing_matrix A.F e * reindexing_matrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexing_matrix, Ne.symm hk])
    (by simp)]
  simp [reindexing_matrix, Matrix.one_apply, eq_comm]

theorem degree_bot_invariant_under_equivalence {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← int_102.Sub.map_bot_1 (reindexing_matrix A.F e), A.dg.reindex e ⊥ (int_102.GeneratedSublattice.bot ι)]

theorem degree_top_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← int_102.Sub.map_top_of_right_inverse (equiv_matrix_mul_symm A e), A.dg.reindex e ⊤ (int_102.GeneratedSublattice.top ι)]

theorem degree_bot_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← int_102.Sub.sum_index_submodule_bot, A.dg.sum_index_submodule _ _ (int_102.GeneratedSublattice.bot ι) (int_102.GeneratedSublattice.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.degree_bound_of_coordinates_mem
  rw [unit, add_zero]

theorem degree_top_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← int_102.Sub.sum_index_top_top, A.dg.sum_index_submodule _ _ (int_102.GeneratedSublattice.top ι) (int_102.GeneratedSublattice.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degree_top_1
  rw [unit, add_zero]

theorem degree_bot_top (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degree_bot_sum_unit, degree_bot_invariant_under_equivalence A (Equiv.emptySum (Fin 0) Unit), ← degree_top_sum_unit,
      degree_top_equiv A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.degree_bound_of_coordinates_mem, A.degree_top_1⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← degree_bot_invariant_under_equivalence A e, degree_bot_sum_unit, ← degree_top_equiv A e, degree_top_sum_unit]
    exact ih

end degree_bot_and_top_eq_zero

theorem prime_splitting_condition_holds : degree_bot_and_top_eq_zero := fun A ι _ => by
  rw [degree_bot_and_top_eq_zero.degree_bot_invariant_under_equivalence A (Fintype.equivFin ι), degree_bot_and_top_eq_zero.degree_top_equiv A (Fintype.equivFin ι)]
  exact degree_bot_and_top_eq_zero.degree_bot_top A _

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1
