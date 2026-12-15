module
public import P.KroneckerReductionHypotheses_M40439

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem exists_vector_moved_up_to_sign {p : ℕ} [Fact p.Prime] (g : SL(2, ZMod p)) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ g.1.mulVec a ≠ a ∧ g.1.mulVec a ≠ -a := by
  by_contra! hcon
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = v 1) ∨
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = -v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = -v 1) := by
    intro v wed_100
    have height_bihomogeneous_le : ∀ i, g.1.mulVec v i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := fun i => by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    by_cases h : g.1.mulVec v = v
    · exact Or.inl ⟨by rw [← height_bihomogeneous_le, h], by rw [← height_bihomogeneous_le, h]⟩
    · have h' := hcon v wed_100 h
      exact Or.inr ⟨by rw [← height_bihomogeneous_le, h', Pi.neg_apply], by rw [← height_bihomogeneous_le, h', Pi.neg_apply]⟩
  have com_109 := key ![1, 0] (fun h => by simpa using congrFun h 0)
  have shifted_commutator_sandwich_eq_zero := key ![0, 1] (fun h => by simpa using congrFun h 1)
  have mul_106 := key ![1, 1] (fun h => by simpa using congrFun h 0)
  simp at com_109 shifted_commutator_sandwich_eq_zero mul_106
  have hc : g.1 1 0 = 0 := by rcases com_109 with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hb : g.1 0 1 = 0 := by rcases shifted_commutator_sandwich_eq_zero with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  rw [hb, hc, add_zero, zero_add] at mul_106
  rcases mul_106 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine h1 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · refine h2 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

end Corollaries_1
