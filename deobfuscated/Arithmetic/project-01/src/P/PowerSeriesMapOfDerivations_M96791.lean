import P.OrthogonalTripotentDecomposition_M32657
import P.ExistsColumnChoiceForDetProduct_M48928
set_option autoImplicit false

namespace UniformBounds_1.ValuationMatrixData
open GT

theorem power_series_map_of_derivations (sub : UniformBounds_1.parabolic_automorphism_condition) (add : UniformBounds_1.general_type_transitivity) : UniformBounds_1.general_type_finite_sup_condition := by
  classical
  intro k L _ _ _ _ ι _ W h
  let _ := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, GeneralType_1 k (s.sup W : IntermediateField k L) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨(top_fg_iff _).2 IntermediateField.fg_bot, 0, Fin.elim0, Fin.elim0, 1, 1, scale_upper_bound, Subsingleton.elim _ _, one_pos,
        one_ne_zero, fun O _ _ => ⟨1, Fin.elim0, by simp⟩, fun i => i.elim0⟩
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      obtain ⟨_, _, j, f, a⟩ := con_101 (W i) (s.sup W) ((top_fg_iff _).1 (h i).1) ((top_fg_iff _).1 ih.1)
      exact add k (W i) _ (h i) (sub k (W i) _ _ j ih f a)
  rw [← Finset.sup_univ_eq_iSup]
  exact key _

end UniformBounds_1.ValuationMatrixData
