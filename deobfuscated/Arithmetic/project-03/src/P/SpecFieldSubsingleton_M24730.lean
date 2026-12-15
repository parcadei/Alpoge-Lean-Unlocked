import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace geometrically_integral_of_transcendental

open CategoryTheory Limits AlgebraicGeometry TensorProduct

lemma is_domain_tensor_subalgebra {F K Ω : Type} [Field F] [Field K] [Algebra F K] [Field Ω] [Algebra F Ω]
    [IsDomain (Ω ⊗[F] K)] (A : Subalgebra F K) : IsDomain (A ⊗[F] Ω) := by
  have hinj : Function.Injective (Algebra.TensorProduct.map A.val (AlgHom.id F Ω)) :=
    TensorProduct.map_injective_of_flat_flat (R := F) A.val.toLinearMap
      (LinearMap.id : Ω →ₗ[F] Ω) Subtype.val_injective Function.injective_id
  let f : A ⊗[F] Ω →ₐ[F] Ω ⊗[F] K :=
    (Algebra.TensorProduct.comm F K Ω).toAlgHom.comp
      (Algebra.TensorProduct.map A.val (AlgHom.id F Ω))
  exact Function.Injective.isDomain f ((Algebra.TensorProduct.comm F K Ω).injective.comp hinj)

lemma spec_field_subsingleton (F : Type) [Field F] : Subsingleton (Spec (.of F)) :=
  ⟨fun p q => PrimeSpectrum.ext (by
    have := p.isPrime
    have := q.isPrime
    rw [Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal])⟩

lemma affine_base_change_of_tensor_domain {F Ω A : Type} [Field F] [Field Ω] [Algebra F Ω] [CommRing A]
    [Algebra F A] [IsDomain (A ⊗[F] Ω)] {X Z : Scheme.{0}} (t : X ⟶ Spec (.of F))
    (c : Spec (.of A) ⟶ X) (hc : c ≫ t = Spec.map (CommRingCat.ofHom (algebraMap F A)))
    (fst : Z ⟶ X) (snd : Z ⟶ Spec (.of Ω))
    (h : IsPullback fst snd t (Spec.map (CommRingCat.ofHom (algebraMap F Ω)))) :
    IsIntegral (pullback fst c) := by
  have h2 : IsPullback (pullback.snd fst c) (pullback.fst fst c ≫ snd)
      (Spec.map (CommRingCat.ofHom (algebraMap F A)))
      (Spec.map (CommRingCat.ofHom (algebraMap F Ω))) := by
    rw [← hc]
    exact (IsPullback.paste_horiz (IsPullback.of_hasPullback fst c) h.flip).flip
  let e := h2.isoPullback ≪≫ pullbackSpecIso F A Ω
  have : Nonempty ↥(pullback fst c) := ⟨e.inv (Nonempty.some inferInstance)⟩
  exact isIntegral_of_isOpenImmersion e.hom

lemma is_integral_of_overlapping_open_cover {Z U V : Scheme.{0}} (f : U ⟶ Z) (g : V ⟶ Z) [IsOpenImmersion f]
    [IsOpenImmersion g] [IsIntegral U] [IsIntegral V]
    (hcov : Set.range f ∪ Set.range g = Set.univ) (h_loc_14297 : (Set.range f ∩ Set.range g).Nonempty) :
    IsIntegral Z := by
  have hst : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := by
    intro z
    have hz : z ∈ Set.range f ∪ Set.range g := hcov ▸ Set.mem_univ z
    rcases hz with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · exact isReduced_of_injective (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv
        (asIso (f.stalkMap u)).commRingCatIsoToRingEquiv.injective
    · exact isReduced_of_injective (asIso (g.stalkMap v)).commRingCatIsoToRingEquiv
        (asIso (g.stalkMap v)).commRingCatIsoToRingEquiv.injective
  have : IsReduced Z := isReduced_of_isReduced_stalk Z
  have minimal_relation_of_independent_eval : ∀ {W : Scheme.{0}} (k : W ⟶ Z) [IsIntegral W], IsIrreducible (Set.range k) := by
    intro W k _
    rw [← Set.image_univ]
    exact (irreducibleSpace_def W |>.1 inferInstance).image k k.continuous.continuousOn
  have hsub : Set.range g ⊆ _root_.closure (Set.range f) := by
    intro x hx
    rw [mem_closure_iff]
    intro N hN h_loc_6434
    obtain ⟨w, hw⟩ := (minimal_relation_of_independent_eval g).2 N (Set.range f) hN f.isOpenEmbedding.isOpen_range ⟨x, hx, h_loc_6434⟩
      ⟨h_loc_14297.some, h_loc_14297.some_mem.2, h_loc_14297.some_mem.1⟩
    exact ⟨w, hw.2⟩
  have huniv : _root_.closure (Set.range f) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hcov]
    exact Set.union_subset subset_closure hsub
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def]
    have := isIrreducible_iff_closure.2 (minimal_relation_of_independent_eval f)
    rw [huniv] at this
    exact this
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end geometrically_integral_of_transcendental

open CategoryTheory Limits AlgebraicGeometry TensorProduct in
theorem scheme_field_criterion_2 : field_base_change_condition := by
  intro exists_iterate_stable_prime_subset F K _ _ _ _ φ G hK _
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro Ω _ _ Z fst snd h
  have : IsDomain (Ω ⊗[F] K) := exists_iterate_stable_prime_subset F K hK.1 hK Ω
  have := geometrically_integral_of_transcendental.is_domain_tensor_subalgebra (Ω := Ω) (exists_seq_lift_with_algebraic_extension F φ)
  have := geometrically_integral_of_transcendental.is_domain_tensor_subalgebra (Ω := Ω) (exists_seq_lift_with_algebraic_extension F φ⁻¹)
  have := G.first_chart_condition
  have := G.second_chart_condition
  have := geometrically_integral_of_transcendental.affine_base_change_of_tensor_domain G.t G.a G.reduced_period_matrix_estimate fst snd h
  have := geometrically_integral_of_transcendental.affine_base_change_of_tensor_domain G.t G.b G.inr_desc_1 fst snd h
  have := geometrically_integral_of_transcendental.spec_field_subsingleton F
  have hy : Surjective (Spec.map (CommRingCat.ofHom (algebraMap F Ω))) :=
    ⟨fun x => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have hfst : Surjective fst := MorphismProperty.of_isPullback h.flip hy
  refine geometrically_integral_of_transcendental.is_integral_of_overlapping_open_cover (pullback.fst fst G.a) (pullback.fst fst G.b) ?_ ?_
  · rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, ← Set.preimage_union, G.cover,
      Set.preimage_univ]
  · obtain ⟨p⟩ : Nonempty (Spec (.of ↥(exists_seq_lift_with_algebraic_extension F φ ⊔ exists_seq_lift_with_algebraic_extension F φ⁻¹))) := inferInstance
    obtain ⟨z, hz⟩ := hfst.surj (G.a (spec (Subalgebra.inclusion
      (le_sup_left (b := exists_seq_lift_with_algebraic_extension F φ⁻¹))).toRingHom p))
    refine ⟨z, ?_, ?_⟩
    · rw [Scheme.Pullback.range_fst]
      exact ⟨_, hz.symm⟩
    · rw [Scheme.Pullback.range_fst]
      refine ⟨spec (Subalgebra.inclusion (le_sup_right (a := exists_seq_lift_with_algebraic_extension F φ))).toRingHom p, ?_⟩
      rw [hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, G.meet.w]

end w_arith.SmoothCurve_1
