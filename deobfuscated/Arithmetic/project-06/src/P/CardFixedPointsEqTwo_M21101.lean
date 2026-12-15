module

public import P.ProjectivePermutationAction_M26195
public import P.MatrixSquareEqTraceSmulSubDetSmul_M06485
public import P.QuadraticSplitsOverPrimeSquareField_M31141
public import P.SplitMatrixDiscriminantCriterion_M17360

@[expose] public section

namespace Corollaries_1

variable {p : ℕ} [Fact p.Prime]

theorem card_fixed_points_eq_two {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) (hp : ¬ p ∣ orderOf g) :
    {x | projective_permutation_action p g x = x}.ncard = 2 := by
  set f := algebraMap (ZMod p) (GaloisField p 2)
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
  set G := Matrix.GeneralLinearGroup.map f g
  have hG : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f.mapMatrix M := rfl
  have trace_bound_of_entry_bounds : Matrix.trace (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f M.trace := by
    rw [hG]; simp [Matrix.trace_fin_two]
  have dif_105 : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)).det = f M.det := by
    rw [hG, RingHom.map_det]
  have h_loc_359 : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    intro h
    apply traceless_part_of_coprime_order hg hp
    rw [Matrix.det_fin_two]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two]
    simp
    linear_combination -h
  obtain ⟨z, hz⟩ := quadratic_splits_over_prime_square_field (p := p) (-M.trace) M.det
  have key := split_matrix_discriminant_criterion G ⟨z, by rw [trace_bound_of_entry_bounds, dif_105]; simpa [sub_eq_add_neg] using hz⟩
    (by
      rw [trace_bound_of_entry_bounds, dif_105]
      intro h
      apply h_loc_359
      apply f.injective
      simpa [map_sub, map_mul, map_pow, map_ofNat] using h)
  exact key

end Corollaries_1
