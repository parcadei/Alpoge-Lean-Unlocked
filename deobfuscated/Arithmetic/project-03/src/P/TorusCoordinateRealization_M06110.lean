import P.FrobeniusScalingOfPowMemSubring_M11475

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron_1

namespace polynomial_elimination_condition_holds_10

variable {k : Type} [Field k]

def toΓ (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) : CommRingCat.of k ⟶ Γ(Z.left, U) :=
  Spec.preimage (U.2.fromSpec ≫ Z.hom)

lemma spec_map_sections (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) :
    Spec.map (toΓ Z U) = U.2.fromSpec ≫ Z.hom := Spec.map_preimage _

abbrev hypersurface_bound_of_jacobian (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) : Algebra k Γ(Z.left, U) :=
  (toΓ Z U).hom.toAlgebra

lemma affine_open_ring_finite_type (Z : Over (Spec (.of k))) (int_109 : relative_scheme_condition Z) (U : Z.left.affineOpens) :
    let := hypersurface_bound_of_jacobian Z U; Algebra.FiniteType k Γ(Z.left, U) := by
  have := int_109.1
  have : LocallyOfFiniteType (Spec.map (toΓ Z U)) := by
    have h1 : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec _
    have h2 : LocallyOfFiniteType U.2.fromSpec := locallyOfFiniteType_of_isOpenImmersion _
    rw [spec_map_sections]; exact @locallyOfFiniteType_comp _ _ _ _ _ h2 int_109.1
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this

def exists_adjoin_lift (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) :
    let := hypersurface_bound_of_jacobian Z U; spec k Γ(Z.left, U) ⟶ Z :=
  let := hypersurface_bound_of_jacobian Z U
  Over.homMk U.2.fromSpec (spec_map_sections Z U).symm

def TorusCoordinateRealization (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) (Ω : Type) [Field Ω] [Algebra k Ω] :
    Type :=
  {φ : Γ(Z.left, U) ⟶ CommRingCat.of Ω // toΓ Z U ≫ φ = CommRingCat.ofHom (algebraMap k Ω)}

lemma affine_open_field_points (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) (Ω : Type) [Field Ω]
    [Algebra k Ω] (h : letI := hypersurface_bound_of_jacobian Z U; Module.Finite k Γ(Z.left, U)) : Finite (TorusCoordinateRealization Z U Ω) := by
  let := hypersurface_bound_of_jacobian Z U
  refine Finite.of_injective (β := Γ(Z.left, U) →ₐ[k] Ω)
    (fun φ => { toRingHom := φ.1.hom, commutes' := fun c => ?_ }) ?_
  · exact congrArg (fun f => f.hom c) φ.2
  · intro a b hab
    apply Subtype.ext
    ext x
    exact congrArg (fun f : Γ(Z.left, U) →ₐ[k] Ω => f x) hab

local instance h_arg_9564 (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) :
    IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec _

lemma affine_local_scheme_criterion (Z : Over (Spec (.of k))) (int_109 : relative_scheme_condition Z)
    (h : ∀ U : Z.left.affineOpens, letI := hypersurface_bound_of_jacobian Z U; Module.Finite k Γ(Z.left, U))
    (Ω : Type) [Field Ω] [Algebra k Ω] : Finite (spec k Ω ⟶ Z) := by
  have := int_109.2
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : Z.left.affineOpens => (U.1 : Set Z.left)) (fun U => U.1.isOpen) (fun x _ => by
      obtain ⟨V, hV, hxV, -⟩ :=
        (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.left.isBasis_affineOpens)
        (show x ∈ (⊤ : Z.left.Opens) from trivial)
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩)
  have hU : ∀ P : spec k Ω ⟶ Z, ∃ U ∈ t,
      Set.range ⇑P.left ⊆ Set.range ⇑(U : Z.left.affineOpens).2.fromSpec := by
    intro P
    let pt : Spec (.of Ω) := default
    obtain ⟨U, hUt, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (P.left pt)))
    refine ⟨U, hUt, ?_⟩
    rintro _ ⟨y, rfl⟩
    have e := IsAffineOpen.range_fromSpec U.2
    rw [e, Subsingleton.elim (α := Spec (.of Ω)) y pt]
    exact hx
  choose U hUt h_loc_3192 using hU
  have key : ∀ P : spec k Ω ⟶ Z,
      toΓ Z (U P) ≫ Spec.preimage (IsOpenImmersion.lift (U P).2.fromSpec P.left (h_loc_3192 P)) =
        CommRingCat.ofHom (algebraMap k Ω) := by
    intro P
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, spec_map_sections, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w P
  let F : (spec k Ω ⟶ Z) → Σ V : t, TorusCoordinateRealization Z V.1 Ω := fun P =>
    ⟨⟨U P, hUt P⟩, ⟨Spec.preimage (IsOpenImmersion.lift (U P).2.fromSpec P.left (h_loc_3192 P)), key P⟩⟩
  let G : (Σ V : t, TorusCoordinateRealization Z V.1 Ω) → ((spec k Ω).left ⟶ Z.left) := fun x =>
    Spec.map x.2.1 ≫ x.1.1.2.fromSpec
  have h_loc_23403 : ∀ P, G (F P) = P.left := fun P => by
    simp only [G, F, Spec.map_preimage, IsOpenImmersion.lift_fac]
  have : ∀ V : t, Finite (TorusCoordinateRealization Z V.1 Ω) := fun V => affine_open_field_points Z V.1 Ω (h V.1)
  refine Finite.of_injective F fun P Q hPQ => ?_
  have := congrArg G hPQ
  rw [h_loc_23403, h_loc_23403] at this
  exact Over.OverMorphism.ext this

lemma exists_field_map_of_not_finite (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (h : ¬ Module.Finite k A) : ∃ f : A →ₐ[k] field_extension_type k, extension_point_condition f := by
  have : Nontrivial A := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact h inferInstance
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  have : Module.Finite (MvPolynomial (Fin s) k) A := hfin
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exfalso
      apply h
      have : Module.Finite k (MvPolynomial (Fin 0) k) :=
        Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toLinearEquiv
      exact Module.Finite.trans (MvPolynomial (Fin 0) k) A
    · exact hs
  let S := Algebra.adjoin k {exists_complex_lattice_realization k}
  let e₀ : MvPolynomial (Fin s) k →ₐ[k] S := MvPolynomial.aeval
    (fun i => if i.val = 0 then ⟨exists_complex_lattice_realization k, Algebra.self_mem_adjoin_singleton k _⟩ else 0)
  let e : MvPolynomial (Fin s) k →ₐ[k] field_extension_type k := S.val.comp e₀
  have : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  obtain ⟨Q, -, hQ, hQP⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker e) (⊥ : Ideal A)
    ((Ideal.comap_bot_of_injective (algebraMap (MvPolynomial (Fin s) k) A) hinj).le.trans bot_le)
  have exists_det_difference_representation : Q.comap (algebraMap (MvPolynomial (Fin s) k) A) = RingHom.ker e := hQP
  let R' := MvPolynomial (Fin s) k ⧸ Q.comap (algebraMap (MvPolynomial (Fin s) k) A)
  let emb : R' →+* field_extension_type k := Ideal.Quotient.lift _ e.toRingHom (fun a ha => by
    rw [exists_det_difference_representation] at ha
    exact ha)
  let : Algebra R' (field_extension_type k) := emb.toAlgebra
  have h_loc_6245 : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, exists_det_difference_representation]
    exact hx
  have : Module.IsTorsionFree R' (field_extension_type k) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr h_loc_6245
  have : Module.IsTorsionFree R' (A ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  let h' : (A ⧸ Q) →ₐ[R'] field_extension_type k := IsAlgClosed.lift
  let f₀ : A →+* field_extension_type k := h'.toRingHom.comp (Ideal.Quotient.mk Q)
  have hfg : ∀ b, f₀ (g b) = e b := fun b => by
    have : Ideal.Quotient.mk Q (g b) =
        algebraMap R' (A ⧸ Q) (Ideal.Quotient.mk _ b) := rfl
    show h' (Ideal.Quotient.mk Q (g b)) = e b
    rw [this, h'.commutes]
    rfl
  let f : A →ₐ[k] field_extension_type k := AlgHom.mk f₀ (fun c => by
    have := hfg (algebraMap k _ c)
    rw [g.commutes, e.commutes] at this
    exact this)
  refine ⟨f, ‹Algebra.FiniteType k A›, (AlgHom.mem_range f).mpr ⟨g (MvPolynomial.X ⟨0, hs⟩), ?_⟩,
    fun y => ?_⟩
  · show f₀ (g _) = _
    rw [hfg]
    simp [e, e₀]
  · rw [mem_integralClosure_iff]
    obtain ⟨p, hp, hpy⟩ := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) y
    refine ⟨p.map e₀.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap S (field_extension_type k)).comp e₀.toRingHom =
        f₀.comp (algebraMap (MvPolynomial (Fin s) k) A) := RingHom.ext fun b => (hfg b).symm
    rw [this]
    show Polynomial.eval₂ _ (f₀ y) p = 0
    rw [← Polynomial.hom_eval₂, hpy, map_zero]

lemma exists_curve_coordinate_support (Z : Over (Spec (.of k))) (int_109 : relative_scheme_condition Z) (U : Z.left.affineOpens)
    (h : letI := hypersurface_bound_of_jacobian Z U; ¬ Module.Finite k Γ(Z.left, U)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : spec k R ⟶ Z) (f : R →ₐ[k] field_extension_type k),
      IsOpenImmersion j.left ∧ extension_point_condition f := by
  let := hypersurface_bound_of_jacobian Z U
  have := affine_open_ring_finite_type Z int_109 U
  obtain ⟨f, hf⟩ := exists_field_map_of_not_finite (k := k) Γ(Z.left, U) h
  exact ⟨Γ(Z.left, U), inferInstance, inferInstance, exists_adjoin_lift Z U, f,
    IsAffineOpen.isOpenImmersion_fromSpec _, hf⟩

end polynomial_elimination_condition_holds_10

theorem polynomial_elimination_condition_holds_10 : polynomial_system_elimination_condition := by
  intro k _ Z int_109
  by_cases h : ∀ U : Z.left.affineOpens,
      letI := polynomial_elimination_condition_holds_10.hypersurface_bound_of_jacobian Z U; Module.Finite k Γ(Z.left, U)
  · exact Or.inl fun Ω _ _ => polynomial_elimination_condition_holds_10.affine_local_scheme_criterion Z int_109 h Ω
  · obtain ⟨U, hU⟩ := not_forall.mp h
    exact Or.inr (polynomial_elimination_condition_holds_10.exists_curve_coordinate_support Z int_109 U hU)

end w_arith.AbelianHeights_1.WeierstrassModelHeights
