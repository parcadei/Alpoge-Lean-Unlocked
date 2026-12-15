module
public import P.WeightedPolynomialHom_M51505

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace elimination_of_polynomial_substitution

noncomputable def twisted_modular_coordinate {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (j : ι ⊕ Fin 2) : ℂ :=
  σ (augmented_weighted_family k g (Sum.map (⇑u⁻¹) id j) x)

theorem aeval_rename_augmented_family {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    MvPolynomial.aeval (twisted_modular_coordinate k g σ u x) P =
      σ (MvPolynomial.aeval (augmented_weighted_family k g)
        (MvPolynomial.rename (Sum.map (⇑u⁻¹) id) (P.map (σ.symm : ℂ →+* ℂ))) x) := by
  have key : (MvPolynomial.aeval (twisted_modular_coordinate k g σ u x) : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ).toRingHom =
      (σ : ℂ →+* ℂ).comp ((Pi.evalRingHom (fun _ : ℍ × ℂ => ℂ) x).comp
        ((MvPolynomial.aeval (augmented_weighted_family k g)).toRingHom.comp
          ((MvPolynomial.rename (Sum.map (⇑u⁻¹) id)).toRingHom.comp
            (MvPolynomial.map (σ.symm : ℂ →+* ℂ))))) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro j
      simp [twisted_modular_coordinate]
  exact congrArg (fun F : MvPolynomial (ι ⊕ Fin 2) ℂ →+* ℂ => F P) key

theorem q_expansion_coefficient_equivariance (h_le_4120 : modular_relation_preserved_by_rename_and_map) {N : ℕ} {ι : Type} [Fintype ι] {k : ι → ℕ}
    {g : ∀ i, ModularForm (Gamma N) (k i)} {σ : ℂ ≃+* ℂ} {u : Equiv.Perm ι} (x : ℍ × ℂ) (hN : 1 ≤ N)
    (hk : ∀ i, k (u i) = k i)
    (hcoeff : ∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m)
    {P : MvPolynomial (ι ⊕ Fin 2) ℂ} (hP : MvPolynomial.aeval (augmented_weighted_family k fun i => g i) P = 0) :
    MvPolynomial.aeval (twisted_modular_coordinate k (fun i => g i) σ u x) P = 0 := by
  have hk' : ∀ i, k (u⁻¹ i) = k i := fun i => by
    simpa using (hk (u⁻¹ i)).symm
  have hg : ∀ a b, a = b → ∀ m, (qExpansion N (g a)).coeff m = (qExpansion N (g b)).coeff m := by
    rintro a b rfl m
    rfl
  have h_loc_5654 : ∀ i m, σ.symm ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u⁻¹ i))).coeff m := by
    intro i m
    rw [RingEquiv.symm_apply_eq, hcoeff]
    exact hg _ _ (by simp) m
  have h := h_le_4120 N ι k g σ.symm u⁻¹ hN hk' h_loc_5654 P hP
  rw [aeval_rename_augmented_family]
  rw [h]
  simp

end elimination_of_polynomial_substitution

open elimination_of_polynomial_substitution in
theorem polynomial_specialization_condition_78 : elimination_of_polynomial_substitution := by
  intro h_le_4120 N ι _ k g σ u τ μ hN hk hcoeff
  set exists_finite_bihomogeneous_relations := augmented_weighted_family k fun i => g i
  let Φ : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (twisted_modular_coordinate k (fun i => g i) σ u (τ, μ))
  have hA : weighted_modular_subalgebra k (fun i => g i) = (MvPolynomial.aeval exists_finite_bihomogeneous_relations).range :=
    Algebra.adjoin_range_eq_range_aeval ℂ exists_finite_bihomogeneous_relations
  let f : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] weighted_modular_subalgebra k (fun i => g i) :=
    (Subalgebra.equivOfEq _ _ hA).symm.toAlgHom.comp (MvPolynomial.aeval exists_finite_bihomogeneous_relations).rangeRestrict
  have hf : Function.Surjective f :=
    (Subalgebra.equivOfEq _ _ hA).symm.surjective.comp (MvPolynomial.aeval exists_finite_bihomogeneous_relations).rangeRestrict_surjective
  have com_102 : ∀ P, (f P : ℍ × ℂ → ℂ) = MvPolynomial.aeval exists_finite_bihomogeneous_relations P := fun P => rfl
  have exists_det_difference_representation : RingHom.ker f.toRingHom ≤ RingHom.ker Φ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : MvPolynomial.aeval exists_finite_bihomogeneous_relations P = 0 := by
      rw [← com_102]
      exact congrArg Subtype.val hP
    exact q_expansion_coefficient_equivariance h_le_4120 (τ, μ) hN hk hcoeff h0
  let ψ := AlgHom.liftOfSurjective f hf Φ exists_det_difference_representation
  have hgen : ∀ j, ψ (graded_generator k (fun i => g i) j) = twisted_modular_coordinate k (fun i => g i) σ u (τ, μ) j := by
    intro j
    have he : graded_generator k (fun i => g i) j = f (MvPolynomial.X j) := by
      apply Subtype.ext
      rw [com_102]
      simp [graded_generator, exists_finite_bihomogeneous_relations]
    rw [he, AlgHom.liftOfSurjective_apply]
    simp [Φ]
  refine ⟨ψ, fun i => ?_, ?_, ?_⟩
  · rw [hgen]; simp [twisted_modular_coordinate, augmented_weighted_family, weighted_polynomial_hom]
  · rw [hgen]; simp [twisted_modular_coordinate, augmented_weighted_family, weighted_polynomial_hom]
  · rw [hgen]; simp [twisted_modular_coordinate, augmented_weighted_family, weighted_polynomial_hom]

end w_arith.Variants_1.is_surjective_mod_prime
