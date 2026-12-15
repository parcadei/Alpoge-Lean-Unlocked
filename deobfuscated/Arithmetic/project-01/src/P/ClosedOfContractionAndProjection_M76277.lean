import P.ExistsBoundedRadicalCertificate_M02337
import P.ContDiffClmApplyOfContDiff_M96074
set_option autoImplicit false

namespace SmoothHypersurfaces_1.centralizes_rational_vector
open MvPolynomial

theorem closed_of_contraction_and_projection : EquivariantRadialContraction → ConvexProjectionFamily → measured_family_condition → Closed_1 := by
  intro exists_bihomogeneous_coordinates adjoint_commutator_estimate exists_prescribed_valuations n S _ _ M d F ξ hd hF hξ mul_le_small_rpow
  have L := exists_bihomogeneous_coordinates n S M
  have cp : ∀ i j, Commute ((2 : ℂ) • M.c (.inr i)) (M.p' j) := fun i j =>
    (((show Commute (M.c (.inr i)) (M.c' (.inl j)) from sub_eq_zero.1 ((M.alg.commutator_eq_delta _ _).trans (by simp))).sub_right (M.alg.comm _ _)).smul_right _).smul_left _
  obtain ⟨ρ, hρ⟩ := adjoint_commutator_estimate (Fin n ⊕ Fin n) (Module.End ℂ S) (Sum.elim (fun i => (2 : ℂ) • M.c (.inr i)) M.p') (by
    rintro (i | i) (j | j)
    exacts [((M.alg.comm _ _).smul_right _).smul_left _, cp i j, (cp j i).symm, (L.pp i j).2.2])
  have hp : ∀ j, ρ (X (.inr j)) = M.p' j := fun j => hρ _
  obtain ⟨q, hq, hw⟩ := exists_prescribed_valuations n S M d F ξ (ρ.comp (rename .inl)) hd (fun i => by rw [AlgHom.comp_apply, rename_X]; exact hρ _) hF hξ mul_le_small_rpow
  have em : M.m = ρ.comp (aeval fun i => X (.inl i) + (2 : ℂ) • X (.inr i)) := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, map_add, map_smul, hρ, hp, M.mass_eq_sum, ProjectiveImageCriterion.p', Sum.elim_inl]
    module
  choose Φ hΦ using PolynomialSubstitution_23.abs_val_form_le (ι := Fin n)
  have e : ∀ g, ρ (rename .inl g + ∑ j, X (.inr j) * Φ g j) = M.m g := fun g => by rw [em, AlgHom.comp_apply, hΦ]
  have ce : ∀ s r, Commute (M.e s) (ρ r) ∧ Commute (M.e' s) (ρ r) := fun s r =>
    ⟨PolynomialSubstitution_23.matrix_entry_criterion ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.aeval_tower_eq_eval_map s _).1.smul_right _, (L.f670928 s i).2.1]) r,
      PolynomialSubstitution_23.matrix_entry_criterion ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.aeval_tower_eq_eval_map s _).2.2.1.smul_right _, (L.f670928 s i).2.2.2]) r⟩
  obtain ⟨u, h1, h2⟩ := PolynomialSubstitution_23.exists_quartic_duplication_matrix (ρ : MvPolynomial (Fin n ⊕ Fin n) ℂ →+* Module.End ℂ S) (fun i => M.e (.inl i)) (fun i => M.e (.inr i)) (fun i => M.e' (.inr i))
    (fun i r => (ce _ r).1) (fun i r => (ce _ r).1) (fun i r => (ce _ r).2) (fun i j => M.operator_relations_of_anticommutation.anti _ _) (fun i j => M.operator_relations_of_anticommutation.anti _ _)
    (fun i j => (M.operator_relations_of_anticommutation.operator_relations_of_anticommutation _ _).trans (by simp)) (fun i j => (M.operator_relations_of_anticommutation.operator_relations_of_anticommutation _ _).trans (by simp)) (fun j => X (.inr j)) (fun i => rename .inl (pderiv i F))
    (fun i => Φ (pderiv i F)) (rename .inl ξ + ∑ j, X (.inr j) * Φ ξ j) M.l M.vanishes_on_left q hq
  simp only [RingHom.coe_coe, e, hp] at h1 h2
  refine ⟨u, h1, h2.trans ?_⟩
  have lp : ∀ j v, M.l (M.p' j v) = 0 := fun j v => by
    rw [ProjectiveImageCriterion.p', LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, M.right_eq_left, sub_self, smul_zero]
  rw [AlgHom.comp_apply] at hw
  rw [← e, map_add, LinearMap.add_apply, hw, map_add, M.map_eq_one, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  rw [map_mul, hp, Module.End.mul_apply, lp]
end SmoothHypersurfaces_1.centralizes_rational_vector
