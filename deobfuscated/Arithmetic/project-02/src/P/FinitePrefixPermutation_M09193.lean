import P.ModelLiftingPrinciples_M55303

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry IntermediateField witt_homogeneous_certificate

private theorem generic_point_evaluation (b : WittHomogeneityHypotheses) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (σ : X.functionField →+* L) {p : Spec (.of L) ⟶ X} {f z} (h : has_rational_function_value p f z) (e : p = spec σ ≫ generic_point_morphism X) :
    σ f = z := by
  have v := ((b.dedekind_integrality X X.functionField (generic_point_morphism X)).2.2 L σ).2 f z
  erw [← e] at v
  obtain ⟨_, ⟨a, rfl, rfl⟩, rfl⟩ := v.1 h
  exact congrArg (fun φ => σ (φ.hom a)) (X.stalkClosedPointTo_fromSpecStalk (genericPoint X)).symm

private theorem paired_label_comparison {F : Type} [Field F] {C C' : SmoothCurve_1 F} (e : C'.field ≃ₐ[F] C.field) {f : C.X ⟶ C'.X}
    {g : C'.X ⟶ C.X} (hf : f ≫ C'.hom = C.hom) (hg : g ≫ C.hom = C'.hom)
    (hf' : generic_point_morphism _ ≫ f = spec (e : C'.field →+* C.field) ≫ generic_point_morphism _)
    (hg' : generic_point_morphism _ ≫ g = spec (e.symm : C.field →+* C'.field) ≫ generic_point_morphism _) : f ≫ g = 𝟙 _ := by
  have : IsDominant (generic_point_morphism C.X) := ⟨(dense_iff_closure_eq.2 (genericPoint_spec C.X)).mono
    (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)⟩
  refine ext_of_isDominant_of_isSeparated C.hom (by simp [hf, hg]) (generic_point_morphism C.X) ?_
  rw [reassoc_of% hf', hg', ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    show (e : C'.field →+* C.field).comp e.symm = .id _ from RingHom.ext e.apply_symm_apply]
  simp

theorem finite_prefix_permutation : modular_rank_bound_1 := fun b F _ C C' e => by
  obtain ⟨f, hf, hf'⟩ := b.exists_complex_embedding_extension F C C' e
  obtain ⟨g, hg, hg'⟩ := b.exists_complex_embedding_extension F C' C e.symm
  refine ⟨⟨f, g, paired_label_comparison e hf hg hf' hg', paired_label_comparison e.symm hg hf hg' hf'⟩, hf, fun x x' h => ?_⟩
  obtain ⟨r, hr⟩ := b.adapted_family_of_theta_relations F C'
  let y : C'.FieldValuedPoint := ⟨x.1 ≫ f, by rw [Category.assoc, hf, x.2]⟩
  have m (x : C'.FieldValuedPoint) (u) : u ∈ (r x).1 ↔ u ∈ localRing_1 x.exists_balanced_affine_rescaling := hr x ▸ Iff.rfl
  have l (u) (hu : u ∈ (r y).1) : e u ∈ localRing_1 x.exists_balanced_affine_rescaling ∧ (is_unit_at x.exists_balanced_affine_rescaling (e u) ↔ is_unit_at y.exists_balanced_affine_rescaling u) := by
    obtain ⟨u', h1, h2, h3, -⟩ := (b.log_data C.X C'.X f).2 x.exists_balanced_affine_rescaling u ((m y u).1 hu)
    obtain rfl := generic_point_evaluation b (e : C'.field →+* C.field) h1 hf'
    exact ⟨h2, h3⟩
  refine congrArg Subtype.val (r.injective (Subtype.ext (le_antisymm (fun u hu => (m _ _).2 ((h u).1 (l u hu).1))
    fun u hu => ((r y).1.mem_or_inv_mem u).elim id fun i => ?_)) : y = x')
  rcases eq_or_ne u 0 with rfl | u0
  · exact zero_mem _
  · simpa [m] using ((l _ i).2.1 ⟨by simpa, (l _ i).1, by simpa using (h u).2 ((m _ _).1 hu)⟩).2.2

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
