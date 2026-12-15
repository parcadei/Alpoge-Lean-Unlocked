import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.ComplexFamilyCondition_M01950
import P.LocalCongruenceOfIntertwining_M77392

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.Z
open finite_scale_index finite_scale_index.Z MvPolynomial
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal)
variable {j t R s : ℕ} {F : ℕ → ℕ} {κ ι : Type} {η y : κ → ℂ} {I : Fin s → κ}
theorem graded_fraction_bound_1 (g : GradedFractionGenerators F) (t : ℕ) {k : ℕ} (j R : ℕ) (h : k ≤ 9 * t := by omega) : A k (F^[j] R) ≤ F^[t + j] R :=
  (K.generated_subring_le g h _).trans_eq (Function.iterate_add_apply F t j R).symm
theorem aeval_eq_zero_of_relation (h : y ∈ upper_half_plane_quadruple η) (Q : MvPolynomial κ ℤ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap ℚ] at e ⊢; exact aeval_eq_zero_of_specialization_2 h _ e
theorem aeval_rename_option_1 {K S : Type} [CommRing S] [CommRing K] [Algebra S K] (x : κ → K) (c : κ) (Q : MvPolynomial (Option (Fin s)) S) :
    aeval x (rename (fun o : Option (Fin s) => o.elim c I) Q) = aeval (fun o : Option _ => o.elim (x c) (x ∘ I)) Q :=
  (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
theorem FermionicVacuumRelations.is_transcendence_basis_sum_elim (h : FermionicVacuumRelations R η I) : GaloisRigidEquations η I := ⟨h.1, fun c => by_contra fun t => (h.2 c).elim fun Q q => q.2.2 (by
  rw [map_injective _ (algebraMap ℤ ℚ).injective_int ((algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨h.1, t⟩) _
    ((aeval_map_algebraMap ℚ _ Q).trans q.2.1)).trans (map_zero _).symm), map_zero, map_zero])⟩
theorem FermionicVacuumRelations.reindex_bounded_family (h : FermionicVacuumRelations R η I) (e : polynomial_relation_ideal Alg_100 y = polynomial_relation_ideal Alg_100 η) : FermionicVacuumRelations R y I := by
  have a : y ∈ upper_half_plane_quadruple η := by rw [upper_half_plane_quadruple, ← e]; exact constraint_entry_diag
  have b : η ∈ upper_half_plane_quadruple y := by rw [upper_half_plane_quadruple, e]; exact constraint_entry_diag
  exact ⟨algebraicIndependent_iff.2 fun Q q => algebraicIndependent_iff.1 h.1 Q (aeval_eq_zero_of_specialization_2 (upper_half_plane_comp I b) Q q), fun c => (h.2 c).imp fun Q q =>
    ⟨q.1, (aeval_rename_option_1 y c Q).symm.trans (aeval_eq_zero_of_relation a _ ((aeval_rename_option_1 η c Q).trans q.2.1)),
      fun u => q.2.2 ((aeval_rename_option_1 η c _).symm.trans (aeval_eq_zero_of_relation b _ ((aeval_rename_option_1 y c _).trans u)))⟩⟩
theorem valuation_map_le_one_of_mem [Fintype κ] (h : AlgebraicIndependent ℚ (η ∘ I)) : s ≤ Fintype.card κ :=
  (Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective I (.of_comp h.injective))
theorem relation_ideal_comp_automorphism (τ : ℂ ≃+* ℂ) (h : ∀ a ∈ Alg_100, τ a = a) : polynomial_relation_ideal Alg_100 (τ ∘ η) = polynomial_relation_ideal Alg_100 η := by
  have e : ∀ Q : MvPolynomial κ Alg_100, aeval (τ ∘ η) Q = τ (aeval η Q) := fun Q =>
    (comp_aeval_apply η ({ τ.toRingHom with commutes' := fun a => h a a.2 } : ℂ →ₐ[Alg_100] ℂ) Q).symm
  exact subspace_comparison_of_norm_scaling (mem_algebraic_locus_iff_1.2 fun Q q => by rw [e, q, map_zero]) (mem_algebraic_locus_iff_1.2 fun Q q => τ.injective (by rw [← e, q, map_zero]))
theorem scalar_extension_independent {k : IntermediateField ℚ ℂ} {x : κ → k} : SiegelGeometry.scalar_extension_condition_1.Indep x R ↔ SiegelGeometry.scalar_extension_condition_1.Indep (fun c => (x c : ℂ)) R :=
  forall₂_congr fun f _ => imp_congr_left ((map_eq_zero_iff k.val.toRingHom.toIntAlgHom k.val.injective).symm.trans
    (by rw [comp_aeval_apply]; rfl))
theorem algebraic_of_dependent_1 {z : ℂ} (h : is_dependent_over_set R z) : z ∈ Alg_100 := h.elim fun P p =>
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩)
theorem eval_one_commutes_translation (b : ContainsSpecialLinear_1 R) : ZeroFreePolydisc R (1 : MvPolynomial κ ℂ) :=
  AckermannBounds_1.zero_free_polydisc_const (Int.cast_one (R := ℂ) ▸ AckermannBounds_1.exists_int_eq_coordinate (by exact_mod_cast K.P.exists_rescaled_parameter_bounds b) (K.P.exists_rescaled_parameter_bounds b))
theorem uniform_lie_comparison : A 1 R = ack 6 R := rfl
attribute [local irreducible] A
variable [Fintype κ] (q : absolute_value_condition_2) (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) (h : FermionicVacuumRelations R η I) {P : ι → MvPolynomial κ ℂ}
  (p : ∀ i, ZeroFreePolydisc R (P i) ∧ eval η (P i) ≠ 0)
include q b n h p
theorem FermionicVacuumRelations.exi_104 : FermionicVacuumRelations (A 6 R) (Sum.elim η fun i => (eval η (P i))⁻¹) (Sum.inl ∘ I) := by
  classical
  exact ⟨h.1, Sum.rec (fun c => (h.2 c).mono (le_expanded_bound_of_level_le 6 R)) fun i => scale_add 5 1 R ▸ q s κ η I _ (scale_estimate_of_bounds b (le_expanded_bound_of_level_le 1 R)) (n.trans (le_expanded_bound_of_level_le 1 R))
    (h.mono (le_expanded_bound_of_level_le 1 R)) _ (K.projector_data_of_eval_ratio b n (eval_one_commutes_translation b) (p i).1 (p i).2 ((inv_mul_cancel₀ (p i).2).trans (map_one _).symm))⟩
theorem FermionicVacuumRelations.ext [Fintype ι] (sp : boolean_condition) (n' : Fintype.card ι ≤ R) {ν : Type} [Fintype ν] (π : ν → κ)
    {I' : Fin s → ν} (e : π ∘ I' = I) {x : ν → ℂ} (m : x ∈ upper_half_plane_quadruple (η ∘ π)) (g : SiegelGeometry.scalar_extension_condition_1.Indep (x ∘ I') (A 7 R)) :
    ∃ y ∈ upper_half_plane_quadruple η, y ∘ π = x ∧ ∀ i, eval y (P i) ≠ 0 := by
  obtain ⟨ξ, rfl, e2, pr⟩ : ∃ ξ : κ ⊕ ι → ℂ, ξ ∘ .inl = η ∧ (∀ i, ξ (.inr i) * eval η (P i) = 1) ∧ FermionicVacuumRelations (A 6 R) ξ (.inl ∘ I) :=
    ⟨_, rfl, fun i => inv_mul_cancel₀ (p i).2, h.exi_104 q b n p⟩
  subst e
  have c1 : Fintype.card (κ ⊕ ι) ≤ A 6 R := Fintype.card_sum.trans_le ((Nat.add_le_add n n').trans ((two_mul R).ge.trans
    ((Nat.mul_le_mul_right R (by omega)).trans ((K.exists_bounded_configuration R).trans ((ack_le_ack (by omega) le_rfl).trans (uniform_lie_comparison.ge.trans (stage_bound_mono_1 (by omega) R)))))))
  obtain ⟨y, a, c⟩ := sp s _ ξ _ _ (scale_estimate_of_bounds b (le_expanded_bound_of_level_le 6 R)) c1 pr ν (Sum.inl ∘ π) I' rfl x m (indep_of_le_1 g (iterate_bound_succ 6 R).ge)
  have a' := upper_half_plane_comp Sum.inl a
  refine ⟨y ∘ .inl, a', c, fun i u => ?_⟩
  obtain ⟨Q, hQ⟩ : P i ∈ Set.range (map (algebraMap Alg_100 ℂ)) := mem_range_map_iff_coeffs_subset.2 fun z w =>
    (mem_coeffs_iff.1 w).elim fun m v => ⟨⟨_, algebraic_of_dependent_1 ((p i).1.2 m)⟩, v.2.symm⟩
  have v : ∀ x : κ → ℂ, aeval x Q = eval x (P i) := fun x => by rw [← hQ, eval_map, aeval_def]
  have := mem_algebraic_locus_iff_1.1 a (X (.inr i) * rename .inl Q - 1) (by rw [map_sub, map_mul, aeval_rename, aeval_X, map_one, v, e2, sub_self])
  rw [map_sub, map_mul, aeval_rename, v, u, mul_zero, map_one, zero_sub] at this
  exact one_ne_zero (neg_eq_zero.1 this)
end PolynomialMethods.Z
