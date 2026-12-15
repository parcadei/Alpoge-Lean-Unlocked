import P.Bounded_M82706

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open CategoryTheory AlgebraicGeometry SmoothCurve_1 Limits
namespace valuation_condition_of_matrix

theorem exists_countable_compatible_extension {F K : Type} [Field F] [Field K] [IsAlgClosed K] (χ : F →+* K) :
    ∃ ι : AlgebraicClosure F →+* K, ∀ a, ι (algebraMap F _ a) = χ a := by
  let := χ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] K := IsAlgClosed.lift
  exact ⟨ι.toRingHom, ι.commutes⟩

theorem exists_realization_with_prescribed_basis {A K : Type} [CommRing A] [Field K] [IsAlgClosed K] (P : Ideal A) [P.IsPrime] (χ : A →+* K)
    (h : RingHom.ker χ = P) : ∃ ι : AlgebraicClosure P.ResidueField →+* K, ι.comp (algebraMap A _) = χ := by
  obtain ⟨ι, hι⟩ := exists_countable_compatible_extension (Ideal.ResidueField.lift P χ h.ge fun a ha => Ne.isUnit fun h0 => ha (h.le h0))
  refine ⟨ι, RingHom.ext fun a => (hι (algebraMap A _ a)).trans ?_⟩
  exact Ideal.ResidueField.lift_algebraMap _ _ _ _ a

theorem epi_spec_field {k K : Type} [Field k] [Field K] (ι : k →+* K) : Epi (spec ι) := by
  have : Flat (spec ι) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField k) _
  have : Surjective (spec ι) := ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem projector_height_bound_spec_comp {k K : Type} [Field k] [Field K] (ι : k →+* K) {𝒳 : Scheme.{0}} (q : Spec (.of k) ⟶ 𝒳) :
    witt_homogeneous_certificate.combine_projector_height_bounds (spec ι ≫ q) = witt_homogeneous_certificate.combine_projector_height_bounds q := congrArg q (Subsingleton.elim _ _)

theorem spec_ideal_eq_kernel {A k : Type} [CommRing A] [Field k] (χ : A →+* k) :
    (witt_homogeneous_certificate.combine_projector_height_bounds (spec χ)).asIdeal = RingHom.ker χ := by
  change (IsLocalRing.maximalIdeal k).comap χ = _
  rw [IsLocalRing.maximalIdeal_eq_bot]; rfl

theorem finite_monomial_family_bound {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) (h : section_condition_at f y b) :
    (f.residueFieldMap y).hom.IsIntegral := by
  obtain ⟨Y, u, v, z, _, _, e, rfl, hz⟩ := h
  let I : Ideal (principal_algebra b) := (v z).asIdeal
  let c := spec (Ideal.Quotient.mk I)
  have hs : Function.Surjective ((Ideal.Quotient.mk I).comp (algebraMap A (principal_algebra b))) := fun s => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    induction s using MvPolynomial.induction_on with
    | C a => exact ⟨a, rfl⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨a', ha'⟩ := hq
      exact ⟨a + a', by rw [map_add, ha, ha', map_add, map_add]⟩
    | mul_X p j _ => exact ⟨0, by rw [map_zero, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hz j), mul_zero]⟩
  have hc : IsClosedImmersion (c ≫ spec (algebraMap A (principal_algebra b))) := by
    rw [← Spec.map_comp]
    exact IsClosedImmersion.spec_of_surjective _ hs
  have : I.IsPrime := (v z).isPrime
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := v) (g := c) z
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _) (PrimeSpectrum.ext (Ideal.mk_ker (I := I)).symm)
  have e' : (pullback.fst v c ≫ u) ≫ f = pullback.snd v c ≫ c ≫ spec (algebraMap A (principal_algebra b)) := by
    rw [Category.assoc, e, pullback.condition_assoc]
  have : FormallyUnramified ((pullback.fst v c ≫ u) ≫ f) := by
    rw [e']
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
  have : LocallyOfFiniteType ((pullback.fst v c ≫ u) ≫ f) := by rw [e']; infer_instance
  have h1 : (((pullback.fst v c ≫ u) ≫ f).residueFieldMap w).hom.IsIntegral := by
    let := (((pullback.fst v c ≫ u) ≫ f).residueFieldMap w).hom.toAlgebra
    exact fun a => Algebra.IsSeparable.isIntegral _ a
  rw [Scheme.residueFieldMap_comp] at h1
  rw [← hw]
  exact RingHom.IsIntegral.tower_bot _ _ ((pullback.fst v c ≫ u).residueFieldMap w).hom.injective h1

theorem exists_s_integer_to_valuation_subring {k K : Type} [Field k] [IsAlgClosed k] [Field K] (ι : k →+* K) {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T)
    (o : Spec (.of k) ⟶ T) (p : Spec (.of K) ⟶ 𝒳) (e : p ≫ f = spec ι ≫ o)
    (h : (f.residueFieldMap (witt_homogeneous_certificate.combine_projector_height_bounds p)).hom.IsIntegral) : ∃ q : Spec (.of k) ⟶ 𝒳, spec ι ≫ q = p := by
  have hp := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K 𝒳 p
  have ho := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k T o
  have ht : o (IsLocalRing.closedPoint k) = f (p (IsLocalRing.closedPoint K)) :=
    (projector_height_bound_spec_comp ι o).symm.trans congr(witt_homogeneous_certificate.combine_projector_height_bounds $e.symm)
  generalize Scheme.descResidueField (Scheme.stalkClosedPointTo p) = φ at hp
  generalize Scheme.descResidueField (Scheme.stalkClosedPointTo o) = ψ at ho
  unfold witt_homogeneous_certificate.combine_projector_height_bounds at h
  generalize p (IsLocalRing.closedPoint K) = y at *
  generalize o (IsLocalRing.closedPoint k) = t at *
  subst hp ho ht
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc, ← Category.assoc,
    cancel_mono, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at e
  have hr : ∀ a, φ.hom a ∈ ι.range := fun a => by
    algebraize [ι]
    obtain ⟨g, hg, h0⟩ := h a
    have : IsIntegral k (φ.hom a) := ⟨g.map ψ.hom, hg.map _, by
      rw [Polynomial.eval₂_map, show (algebraMap k K).comp ψ.hom = φ.hom.comp (f.residueFieldMap y).hom from
        congr(CommRingCat.Hom.hom $e.symm), ← Polynomial.hom_eval₂, h0, map_zero]⟩
    exact minpoly.degree_eq_one_iff.mp (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible this))
  let E := RingEquiv.ofBijective ι.rangeRestrict ⟨ι.rangeRestrict.injective, ι.rangeRestrict_surjective⟩
  refine ⟨Spec.map (CommRingCat.ofHom (E.symm.toRingHom.comp (φ.hom.codRestrict _ hr))) ≫ 𝒳.fromSpecResidueField y, ?_⟩
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  exact congrArg Subtype.val (E.apply_symm_apply ⟨φ.hom a, hr a⟩)

end valuation_condition_of_matrix
open valuation_condition_of_matrix

theorem valuation_condition_of_matrix : hypersurface_chart_condition := by
  intro _ _ hN E A _ _ _ _ _ _ C _ _ 𝒳 f i hM k _ o P hP
  obtain ⟨χ, rfl⟩ := Spec.map_surjective o
  let κ := algebraMap k (AlgebraicClosure k)
  obtain ⟨ι, hι⟩ := exists_realization_with_prescribed_basis P.asIdeal (κ.comp χ.hom) (by
    rw [← hP, RingHom.ker_comp_of_injective _ κ.injective]
    exact (spec_ideal_eq_kernel χ.hom).symm)
  have := epi_spec_field ι
  have := epi_spec_field κ
  have key : ∀ p : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = Spec.map χ ∧ ¬(f.stalkMap (witt_homogeneous_certificate.combine_projector_height_bounds p)).hom.FormallySmooth},
      ∃ q : marked_geometric_fiber f P.asIdeal, spec ι ≫ q.1.1 = spec κ ≫ p.1 := fun p => by
    obtain ⟨m, hm⟩ := ((hN E A C 𝒳 f i hM).1 _).1.mp p.2.2
    have e : (spec κ ≫ p.1) ≫ f = spec ι ≫ spec (algebraMap A _) := by
      rw [Category.assoc, p.2.1, ← Spec.map_comp, ← Spec.map_comp]
      exact congr(Spec.map (CommRingCat.ofHom $hι.symm))
    obtain ⟨q, hq⟩ := exists_s_integer_to_valuation_subring ι f _ _ e (by
      obtain ⟨π, -, -, h⟩ := hm
      rw [projector_height_bound_spec_comp]
      exact valuation_condition_of_matrix.finite_monomial_family_bound f _ _ h)
    have h1 : witt_homogeneous_certificate.combine_projector_height_bounds q = witt_homogeneous_certificate.combine_projector_height_bounds p.1 := by rw [← projector_height_bound_spec_comp ι, hq, projector_height_bound_spec_comp]
    have h2 : f (witt_homogeneous_certificate.combine_projector_height_bounds p.1) = P := (congr(witt_homogeneous_certificate.combine_projector_height_bounds $(p.2.1))).trans hP
    refine ⟨⟨(q, m), ?_, ?_⟩, hq⟩
    · rw [← cancel_epi (spec ι), ← e, ← hq, Category.assoc]
    · rw [h2, ← h1] at hm
      exact hm
  choose e he using key
  refine ⟨⟨e, fun p p' h => Subtype.ext ?_⟩, fun p => ?_⟩
  · rw [← cancel_epi (spec κ), ← he, ← he, h]
  · rw [← projector_height_bound_spec_comp κ p.1, ← he, projector_height_bound_spec_comp]; rfl

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
