import P.ModularScaleParameters_M94511

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

namespace archimedean_matrix_bound

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem place_mul_vec_le_height (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ matrix_vector_height V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem matrix_vector_height_pos (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < matrix_vector_height V a := by
  have polynomial_degree_condition_holds_11 : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp polynomial_degree_condition_holds_11
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (place_mul_vec_le_height V a w l)

end archimedean_matrix_bound

theorem archimedean_matrix_estimate : archimedean_matrix_bound := fun _ _ _ _ _ _ _ V a =>
  ⟨archimedean_matrix_bound.place_mul_vec_le_height V a, archimedean_matrix_bound.matrix_vector_height_pos V a⟩

end w_arith.FixedDegree_1
