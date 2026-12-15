import P.SublatticeShiftAndTailConditions_M24443

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.adjoint_mem_and_neg_eigenvalue
open MvPolynomial IsLocalRing
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem prime_specialization_of_uniformizer (exists_subst_hom_preserving_constant : analytic_polynomial_condition_14) : local_ideal_condition_of_flat_projective_family := by
  rintro N n d a b A _ _ _ I m fl l ⟨i, hi⟩
  have even_height_reindex : I = exists_nsmul_mem_lattice_span (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
  have h_loc_6023 : exists_nsmul_mem_lattice_span I = I := (congrArg exists_nsmul_mem_lattice_span even_height_reindex).trans ((exists_subst_hom_preserving_constant N A _).2.1.trans even_height_reindex.symm)
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := m.integral (FractionRing A) (algebraMap _ _)
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := m.integral _ (residue A)
  have e : I = Q.comap (map (algebraMap A (FractionRing A))) := le_antisymm (fun f h => (definable_formula_exists_arrays _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h)⟩) fun f h => h_loc_6023.le fun j => by
    obtain ⟨e, he⟩ := (definable_formula_exists_arrays _).1 h j
    rw [← map_X (algebraMap A (FractionRing A)), ← map_pow, ← map_mul] at he
    obtain ⟨_, ⟨u, hu, rfl⟩, t⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := Fin N))) (is_polynomial_map N (FractionRing A)) I _).1 he
    exact ⟨e, fl u _ (nonZeroDivisors.ne_zero hu) t⟩
  have pr : I.IsPrime := e ▸ Ideal.comap_isPrime _ Q
  have k : (⊥ : Ideal (is_polynomial_map N (ResidueField A))).comap (map (residue A)) = (maximalIdeal A).map C := (MvPolynomial.ker_map _).trans (congrArg _ ker_residue)
  refine ⟨I, P.comap (map (residue A)), pr, Ideal.comap_isPrime _ P, le_rfl, fun f h => (p2 _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h)⟩,
    fun u h => by_contra fun u0 => pr.ne_top ((Ideal.eq_top_iff_one I).2 (fl u 1 u0 (I.mul_mem_right _ h))), k ▸ Ideal.comap_mono bot_le, fun h => ?_, fun f h => ?_⟩
  · have := congrArg (eval (Pi.single i 1)) (projection_eq_of_bracket_eq_zero _ h ((IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (l j) j).map _))
    simp [Pi.single_apply] at this
    exact this hi
  obtain ⟨e, he⟩ := (p2 _).1 h i
  rw [← map_X (residue A), ← map_pow, ← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ (map_surjective _ residue_surjective), k] at he
  refine ⟨X i ^ e, fun t => X_ne_zero i (projection_eq_of_bracket_eq_zero _ (p1.mem_of_pow_mem e ?_) (isHomogeneous_X _ i)), he⟩
  rwa [Ideal.mem_comap, map_pow, map_X] at t
end ProjectiveVarieties_1.adjoint_mem_and_neg_eigenvalue
