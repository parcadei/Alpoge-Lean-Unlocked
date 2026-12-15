import P.DifferentialGeneratingSystem_M58251
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.BinaryPolynomial_1.ProjectiveVarieties_1
open Filter Topology MvPolynomial
variable {n : ℕ} {K : Subfield ℂ} {a : Fin n → ℂ}

theorem algebraic_of_maximal_independence (hind : AlgebraicIndependent K a) {κ : Type} (x : κ → ℂ)
    (hmax : ∀ k, ¬ AlgebraicIndependent K fun o : Option (Fin n) => o.elim (x k) a) :
    ∀ k, ∃ P : Polynomial (DifferentialGeneratingSystem n K), P ≠ 0 ∧ P.eval₂ (exists_bounded_degree_map hind) (x k) = 0 := by
  intro k
  have h1 : ¬ Transcendental (Algebra.adjoin K (Set.range a)) (x k) := fun ht =>
    hmax k (AlgebraicIndependent.option_iff.2 ⟨hind, ht⟩)
  obtain ⟨P, hP, hPe⟩ := not_not.1 h1
  let base_change_morphism : Algebra.adjoin K (Set.range a) →+* DifferentialGeneratingSystem n K :=
    (algebraMap (MvPolynomial (Fin n) K) (DifferentialGeneratingSystem n K)).comp hind.aevalEquiv.symm.toRingEquiv.toRingHom
  have h_le_170 : Function.Injective base_change_morphism :=
    (IsFractionRing.injective (MvPolynomial (Fin n) K) (DifferentialGeneratingSystem n K)).comp hind.aevalEquiv.symm.injective
  have hcomp : (exists_bounded_degree_map hind).comp base_change_morphism = (Algebra.adjoin K (Set.range a)).val.toRingHom := by
    refine RingHom.ext fun s => ?_
    show exists_bounded_degree_map hind (algebraMap _ _ (hind.aevalEquiv.symm s)) = (s : ℂ)
    rw [algebra_map_eq_aeval_1, ← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨P.map base_change_morphism, (Polynomial.map_ne_zero_iff h_le_170).2 hP, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  rw [Polynomial.aeval_def] at hPe
  exact hPe

end is_admissible_matrix.BinaryPolynomial_1.ProjectiveVarieties_1
