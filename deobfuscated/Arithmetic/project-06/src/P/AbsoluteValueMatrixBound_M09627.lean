import P.DominatedFunctional_M79335

namespace w_arith.RelativeForm_1

theorem absolute_value_matrix_bound_1 : absolute_value_hypothesis_1 := by
  intro L _ v s N b wed_100 hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := wed_100.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  have h_loc_25190 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, h_loc_25190, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end w_arith.RelativeForm_1
