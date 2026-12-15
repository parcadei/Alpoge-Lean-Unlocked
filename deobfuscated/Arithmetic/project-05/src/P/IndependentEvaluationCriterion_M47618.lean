module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open Module

theorem independent_evaluation_criterion {K : Type} [Field K] {n g : ℕ} (w : Fin g → Fin n → K)
    (hw : Submodule.span K (Set.range w) = ⊤) :
    ∃ I : Fin n → Fin g, (Matrix.of fun i => w (I i)).det ≠ 0 := by
  classical
  obtain ⟨b, hbw, hlo_136, hli⟩ := exists_linearIndependent K (Set.range w)
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → Fin n → K)) := by
    rw [Subtype.range_coe, hlo_136, hw]
  let e : b ≃ Fin n := (Basis.mk hli commuting_matrix_polynomial_relation).indexEquiv (Pi.basisFun K (Fin n))
  have hmem : ∀ i : Fin n, ∃ j, w j = (e.symm i : Fin n → K) := fun i => hbw (e.symm i).2
  refine ⟨fun i => (hmem i).choose, ?_⟩
  have height_bihomogeneous_le : (Matrix.of fun i => w ((hmem i).choose)).row = fun i => (e.symm i : Fin n → K) :=
    funext fun i => (hmem i).choose_spec
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp (by
    rw [height_bihomogeneous_le]; exact hli.comp _ e.symm.injective)
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit).ne_zero

end Corollaries_1.GeneratedCotangent_1
