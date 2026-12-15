import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.MapCoordinatePoly_M15972

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace SchemeGeometry_7

namespace AffinePushout

private theorem is_pushout_comp_iso {C : Type w} [Category.{v} C] {Z X Y P Q : C}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} (H : IsPushout f g inl inr) (e : P ≅ Q) :
    IsPushout f g (inl ≫ e.hom) (inr ≫ e.hom) := by
  have t : IsPushout (𝟙 X) inl (inl ≫ e.hom) e.hom := IsPushout.of_horiz_isIso ⟨by simp⟩
  have h := H.paste_horiz t
  simpa using h

private theorem is_pullback_spec_of_pushout {S R B B' : CommRingCat.{u}} {f : S ⟶ R}
    {f' : S ⟶ B'} {g : R ⟶ B} {g' : B' ⟶ B} (H : IsPushout f f' g g') :
    IsPullback (Spec.map g) (Spec.map g') (Spec.map f) (Spec.map f') :=
  (H.op.map Scheme.Spec).flip

private theorem smooth_spec_map_of_standard_smooth {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : RingHom.IsStandardSmooth (CommRingCat.Hom.hom f)) :
    AlgebraicGeometry.Smooth (Spec.map f) :=
  (AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @AlgebraicGeometry.Smooth)).mpr hf.smooth

theorem exists_standard_smooth_affine_open_1 {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine X] (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom ((V.ι ≫ h).appTop)) := by
  obtain ⟨_, _, V₀, h_ne_zero_1096, h_arg_8601, _, _⟩ :=
    AlgebraicGeometry.Smooth.exists_isStandardSmooth h y
  have h_le_5681 : V₀ ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have eval2_smul_of_is_homogeneous : RingHom.Smooth (CommRingCat.Hom.hom (h.appLE ⊤ V₀ h_le_5681)) :=
    AlgebraicGeometry.HasRingHomProperty.appLE (@AlgebraicGeometry.Smooth) h inferInstance
      ⟨⊤, AlgebraicGeometry.isAffineOpen_top X⟩ ⟨V₀, h_ne_zero_1096⟩ h_le_5681
  obtain ⟨s, hs, h_loc_15005⟩ :=
    (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp
      (RingHom.smooth_iff_locally_isStandardSmooth.mp eval2_smul_of_is_homogeneous)
  obtain ⟨t, polynomial_criterion_of_level_bounds, field_condition_of_dehomogenization_1⟩ : ∃ t ∈ s, y ∈ Y.basicOpen t := by
    by_contra hcon
    push Not at hcon
    have h2 : Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y h_arg_8601)) ''
          (↑s : Set ↑Γ(Y, V₀)))
        ≤ IsLocalRing.maximalIdeal ↑(Y.presheaf.stalk y) := by
      rw [Ideal.span_le]
      rintro z ⟨u, hu, rfl⟩
      exact (IsLocalRing.mem_maximalIdeal _).mpr
        (fun h_loc_23147 => hcon u (Finset.mem_coe.mp hu) ((Y.mem_basicOpen u y h_arg_8601).mpr h_loc_23147))
    have h1 : (1 : ↑(Y.presheaf.stalk y)) ∈
        Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y h_arg_8601)) ''
          (↑s : Set ↑Γ(Y, V₀))) := by
      rw [← Ideal.map_span, hs, Ideal.map_top]
      exact Submodule.mem_top
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr (h2 h1))
  have h_le_3549 : Y.basicOpen t ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have h_loc_10168 : (⊤ : (Y.basicOpen t).toScheme.Opens) ≤ (Y.basicOpen t).ι ⁻¹ᵁ (Y.basicOpen t) := by
    simp
  have : IsLocalization.Away t ↑Γ(Y, Y.basicOpen t) := h_ne_zero_1096.isLocalization_basicOpen t
  have h_loc_5877 := h_loc_15005 t polynomial_criterion_of_level_bounds ↑Γ(Y, Y.basicOpen t)
  have hA : RingHom.IsStandardSmooth
      (CommRingCat.Hom.hom (h.appLE ⊤ (Y.basicOpen t) h_le_3549)) := by
    have h0 : h.appLE ⊤ V₀ h_le_5681 ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op
        = h.appLE ⊤ (Y.basicOpen t) h_le_3549 :=
      AlgebraicGeometry.Scheme.Hom.appLE_map h h_le_5681 (homOfLE (Y.basicOpen_le t)).op
    rw [← h0, CommRingCat.hom_comp]
    exact h_loc_5877
  refine ⟨Y.basicOpen t, field_condition_of_dehomogenization_1, h_ne_zero_1096.basicOpen t, ?_⟩
  have hfin : ((Y.basicOpen t).ι ≫ h).appTop
      = h.appLE ⊤ (Y.basicOpen t) h_le_3549 ≫
        (Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ h_loc_10168 := by
    rw [AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE]
    exact (AlgebraicGeometry.Scheme.Hom.appLE_eq_app ((Y.basicOpen t).ι ≫ h)).symm
  rw [hfin, CommRingCat.hom_comp]
  exact RingHom.isStandardSmooth_respectsIso.1 _
    (asIso ((Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ h_loc_10168)).commRingCatIsoToRingEquiv hA

theorem exists_standard_smooth_factorization {S R B : CommRingCat.{u}} (f : S ⟶ R)
    (hf : Function.Surjective ⇑(CommRingCat.Hom.hom f)) (g : R ⟶ B)
    (hg : RingHom.IsStandardSmooth (CommRingCat.Hom.hom g)) :
    ∃ (B' : CommRingCat.{u}) (f' : S ⟶ B') (g' : B' ⟶ B),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom f') ∧
        Function.Surjective ⇑(CommRingCat.Hom.hom g') ∧
        CategoryTheory.IsPushout f f' g g' := by
  let _ : Algebra (↑S : Type u) (↑R : Type u) := (CommRingCat.Hom.hom f).toAlgebra
  let _ : Algebra (↑R : Type u) (↑B : Type u) := (CommRingCat.Hom.hom g).toAlgebra
  let _ : Algebra (↑S : Type u) (↑B : Type u) :=
    ((CommRingCat.Hom.hom g).comp (CommRingCat.Hom.hom f)).toAlgebra
  have : IsScalarTower (↑S : Type u) (↑R : Type u) (↑B : Type u) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsStandardSmooth (↑R : Type u) (↑B : Type u) := hg
  obtain ⟨B', h_arg_8824, h_loc_15082, exists_valuation_comparison_family, hss, h_arg_4280, e, he⟩ :=
    PolynomialAlgebraData.exists_standard_smooth_lift (↑S : Type u) (↑R : Type u) (↑B : Type u) hf
  have hcoe : ∀ x : (↑R : Type u) ⊗[(↑S : Type u)] B',
      (CommRingCat.Hom.hom (RingEquiv.toCommRingCatIso e.toRingEquiv).hom) x = e x :=
    fun _ => rfl
  have h_loc_19729 : ∀ r : (↑R : Type u),
      (algebraMap (↑R : Type u) (↑B : Type u)) r = (CommRingCat.Hom.hom g) r := fun _ => rfl
  have key := is_pushout_comp_iso
    (CommRingCat.isPushout_tensorProduct (↑S : Type u) (↑R : Type u) B')
    (RingEquiv.toCommRingCatIso e.toRingEquiv)
  have e1 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      (↑R : Type u) →+* ((↑R : Type u) ⊗[(↑S : Type u)] B')) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom = g := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun r => ?_
    simpa [hcoe, h_loc_19729] using e.commutes r
  have e2 : CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : B' →ₐ[(↑S : Type u)]
        ((↑R : Type u) ⊗[(↑S : Type u)] B')).toRingHom) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom
      = CommRingCat.ofHom exists_valuation_comparison_family.toRingHom := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun b => ?_
    simpa [hcoe] using he b
  rw [e1, e2] at key
  exact ⟨CommRingCat.of B', CommRingCat.ofHom (algebraMap (↑S : Type u) B'),
    CommRingCat.ofHom exists_valuation_comparison_family.toRingHom, RingHom.isStandardSmooth_algebraMap.mpr ‹_›, h_arg_4280, key⟩

theorem exists_affine_neighborhood_of_smooth {X A Y : Scheme.{u}} [AlgebraicGeometry.IsAffine X]
    [AlgebraicGeometry.IsAffine A] (i : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion i]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (A₀ : Scheme.{u})
      (_ : AlgebraicGeometry.IsAffine A₀) (f : A₀ ⟶ A) (_ : AlgebraicGeometry.Smooth f)
      (j : V.toScheme ⟶ A₀) (_ : AlgebraicGeometry.IsClosedImmersion j),
      CategoryTheory.IsPullback j (V.ι ≫ h) f i := by
  obtain ⟨V, hyV, hV, hss⟩ := exists_standard_smooth_affine_open_1 h y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  obtain ⟨B', f', g', hf', hg', hpo⟩ :=
    exists_standard_smooth_factorization (i.appTop)
      (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine i).2
      ((V.ι ≫ h).appTop) hss
  have : AlgebraicGeometry.Smooth (Spec.map f') := smooth_spec_map_of_standard_smooth f' hf'
  have : AlgebraicGeometry.IsClosedImmersion (Spec.map g') :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ hg'
  refine ⟨V, hyV, hV, Spec B', inferInstance, Spec.map f' ≫ A.isoSpec.inv, inferInstance,
    V.toScheme.isoSpec.hom ≫ Spec.map g', inferInstance, ?_⟩
  refine (is_pullback_spec_of_pushout hpo).flip.of_iso V.toScheme.isoSpec.symm (Iso.refl _)
    X.isoSpec.symm A.isoSpec.symm ?_ ?_ ?_ ?_
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality (V.ι ≫ h)
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality i

theorem is_pullback_restrict {P B X A : Scheme.{u}} (pb : P ⟶ B) (base_bound_of_witness : P ⟶ X)
    (b : B ⟶ A) (x : X ⟶ A) (H : CategoryTheory.IsPullback pb base_bound_of_witness b x) (U : A.Opens)
    (hle : pb ⁻¹ᵁ (b ⁻¹ᵁ U) ≤ base_bound_of_witness ⁻¹ᵁ (x ⁻¹ᵁ U)) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U))
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict base_bound_of_witness (x ⁻¹ᵁ U))
      (AlgebraicGeometry.morphismRestrict b U)
      (AlgebraicGeometry.morphismRestrict x U) := by
  have t := _root_.AlgebraicGeometry.isPullback_morphismRestrict x U
  have s := _root_.AlgebraicGeometry.isPullback_morphismRestrict pb (b ⁻¹ᵁ U)
  have s2 := s.paste_vert H
  have p : (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U)) ≫
      (AlgebraicGeometry.morphismRestrict b U) =
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict base_bound_of_witness (x ⁻¹ᵁ U)) ≫
        (AlgebraicGeometry.morphismRestrict x U) := by
    rw [← cancel_mono U.ι]
    simp [AlgebraicGeometry.morphismRestrict_ι, H.w]
  refine IsPullback.of_bot ?_ p t
  have e1 : (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict base_bound_of_witness (x ⁻¹ᵁ U)) ≫ (x ⁻¹ᵁ U).ι
      = (pb ⁻¹ᵁ (b ⁻¹ᵁ U)).ι ≫ base_bound_of_witness := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  have e2 : (AlgebraicGeometry.morphismRestrict b U) ≫ U.ι = (b ⁻¹ᵁ U).ι ≫ b :=
    AlgebraicGeometry.morphismRestrict_ι b U
  rw [e1, e2]
  exact s2

end AffinePushout

theorem affine_coordinate_selection :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) [AlgebraicGeometry.IsAffine X]
      (elimination_ideal : X ⟶ Spec (CommRingCat.of k)) (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
      (is_term_of_coordinate_selection : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth is_term_of_coordinate_selection]
      [AlgebraicGeometry.LocallyOfFiniteType is_term_of_coordinate_selection]
      (eval_ring_hom : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion eval_ring_hom],
      eval_ring_hom ≫ is_term_of_coordinate_selection = elimination_ideal →
      ∀ (Y : Scheme.{u}) (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)) (φ : Y ⟶ X)
        [AlgebraicGeometry.Smooth φ], φ ≫ elimination_ideal = self_adjoint_lie_projection_reindex → ∀ y : ↥Y,
        ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (g : Γ(A, ⊤))
          (_ : (φ ≫ eval_ring_hom).base y ∈ A.basicOpen g) (B : Scheme.{u})
          (_ : AlgebraicGeometry.IsAffine B) (pB : B ⟶ Spec (CommRingCat.of k))
          (_ : AlgebraicGeometry.Smooth pB) (_ : AlgebraicGeometry.LocallyOfFiniteType pB)
          (q : B ⟶ (A.basicOpen g).toScheme) (_ : AlgebraicGeometry.Smooth q)
          (_ : ∀ a : ↥((A.basicOpen g).toScheme), ∃ b : ↥B, q.base b = a)
          (_ : q ≫ (A.basicOpen g).ι ≫ is_term_of_coordinate_selection = pB)
          (relation_coefficients : V.toScheme ⟶ B) (_ : AlgebraicGeometry.IsClosedImmersion relation_coefficients)
          (ψ : V.toScheme ⟶ (eval_ring_hom ⁻¹ᵁ A.basicOpen g).toScheme),
          ψ ≫ (eval_ring_hom ⁻¹ᵁ A.basicOpen g).ι = V.ι ≫ φ ∧
            CategoryTheory.IsPullback relation_coefficients ψ q
              (AlgebraicGeometry.morphismRestrict eval_ring_hom (A.basicOpen g)) := by
  intro k _ X _ elimination_ideal A _ is_term_of_coordinate_selection _ _ eval_ring_hom _ _ Y self_adjoint_lie_projection_reindex φ _ _ y
  obtain ⟨V, hyV, hV, A₀, hA₀, transformed_component, hfA, j, hj, Hsq⟩ :=
    AffinePushout.exists_affine_neighborhood_of_smooth eval_ring_hom φ y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  have : AlgebraicGeometry.IsAffine A₀ := hA₀
  have : AlgebraicGeometry.Smooth transformed_component := hfA
  have : AlgebraicGeometry.IsClosedImmersion j := hj
  have h_loc_10244 : transformed_component.base (j.base ⟨y, hyV⟩) = (φ ≫ eval_ring_hom).base y := by
    have hw : (j ≫ transformed_component).base ⟨y, hyV⟩ = ((V.ι ≫ φ) ≫ eval_ring_hom).base ⟨y, hyV⟩ := by rw [Hsq.w]
    exact hw
  have hmem : (φ ≫ eval_ring_hom).base y ∈ Set.range transformed_component.base := ⟨j.base ⟨y, hyV⟩, h_loc_10244⟩
  obtain ⟨matrix_root_coroot_axioms, ⟨valuation_matrix_structure, ⟨g, rfl⟩, rfl⟩, hpU, h_loc_11555⟩ :=
    (AlgebraicGeometry.isBasis_basicOpen A).exists_subset_of_mem_open hmem
      transformed_component.isOpenMap.isOpen_range
  have hle : j ⁻¹ᵁ (transformed_component ⁻¹ᵁ A.basicOpen g) ≤ (V.ι ≫ φ) ⁻¹ᵁ (eval_ring_hom ⁻¹ᵁ A.basicOpen g) := by
    have h_loc_5482 : (j ≫ transformed_component) ⁻¹ᵁ A.basicOpen g = ((V.ι ≫ φ) ≫ eval_ring_hom) ⁻¹ᵁ A.basicOpen g := by
      rw [Hsq.w]
    exact le_of_eq h_loc_5482
  have h_loc_4359 := AffinePushout.is_pullback_restrict j (V.ι ≫ φ) transformed_component eval_ring_hom Hsq
    (A.basicOpen g) hle
  have h_loc_22940 : AlgebraicGeometry.IsAffineOpen (transformed_component ⁻¹ᵁ A.basicOpen g) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top A₀).basicOpen _
  have : AlgebraicGeometry.IsAffine (transformed_component ⁻¹ᵁ A.basicOpen g).toScheme := h_loc_22940
  have h_loc_20194 : AlgebraicGeometry.IsAffineOpen (j ⁻¹ᵁ (transformed_component ⁻¹ᵁ A.basicOpen g)) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen, AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top V.toScheme).basicOpen _
  have : AlgebraicGeometry.IsAffine (j ⁻¹ᵁ (transformed_component ⁻¹ᵁ A.basicOpen g)).toScheme := h_loc_20194
  set W : V.toScheme.Opens := j ⁻¹ᵁ (transformed_component ⁻¹ᵁ A.basicOpen g)
  have hrange : Set.range (W.ι ≫ V.ι).base = Set.range ((W.ι ≫ V.ι).opensRange).ι.base := by
    simp
  obtain ⟨e, h_arg_14299⟩ : ∃ e : W.toScheme ≅ ((W.ι ≫ V.ι).opensRange).toScheme,
      e.hom ≫ ((W.ι ≫ V.ι).opensRange).ι = W.ι ≫ V.ι :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq (W.ι ≫ V.ι) _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have h1 : e.inv ≫ (W.ι ≫ V.ι) = ((W.ι ≫ V.ι).opensRange).ι := by
    rw [Iso.inv_comp_eq]
    exact h_arg_14299.symm
  have h_loc_8681 : AlgebraicGeometry.IsAffineOpen ((W.ι ≫ V.ι).opensRange) :=
    AlgebraicGeometry.isAffineOpen_opensRange (W.ι ≫ V.ι)
  have h_mem_1987 : y ∈ (W.ι ≫ V.ι).opensRange := by
    show y ∈ Set.range (W.ι ≫ V.ι).base
    refine ⟨⟨⟨y, hyV⟩, ?_⟩, rfl⟩
    show transformed_component.base (j.base ⟨y, hyV⟩) ∈ A.basicOpen g
    rw [h_loc_10244]
    exact hpU
  have h_loc_6362 : ∀ a : ↥((A.basicOpen g).toScheme),
      ∃ b : ↥((transformed_component ⁻¹ᵁ A.basicOpen g).toScheme),
        (AlgebraicGeometry.morphismRestrict transformed_component (A.basicOpen g)).base b = a := by
    intro a
    obtain ⟨x, hx⟩ := h_loc_11555 a.2
    have h_loc_23743 : x ∈ transformed_component ⁻¹ᵁ A.basicOpen g := by
      show transformed_component.base x ∈ A.basicOpen g
      rw [hx]
      exact a.2
    refine ⟨⟨x, h_loc_23743⟩, Subtype.ext ?_⟩
    have hb := AlgebraicGeometry.morphismRestrict_base_coe transformed_component (A.basicOpen g)
      (⟨x, h_loc_23743⟩ : ↥(transformed_component ⁻¹ᵁ A.basicOpen g))
    exact hb.trans hx
  have hψ' : V.toScheme.homOfLE hle ≫
      (AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (eval_ring_hom ⁻¹ᵁ A.basicOpen g) ≫
        (eval_ring_hom ⁻¹ᵁ A.basicOpen g).ι) = W.ι ≫ V.ι ≫ φ := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  refine ⟨(W.ι ≫ V.ι).opensRange, h_mem_1987, h_loc_8681, g, hpU, (transformed_component ⁻¹ᵁ A.basicOpen g).toScheme,
    inferInstance,
    (AlgebraicGeometry.morphismRestrict transformed_component (A.basicOpen g)) ≫ (A.basicOpen g).ι ≫ is_term_of_coordinate_selection,
    inferInstance, inferInstance,
    AlgebraicGeometry.morphismRestrict transformed_component (A.basicOpen g), inferInstance, h_loc_6362, rfl,
    e.inv ≫ AlgebraicGeometry.morphismRestrict j (transformed_component ⁻¹ᵁ A.basicOpen g), inferInstance,
    e.inv ≫ (V.toScheme.homOfLE hle ≫
      AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (eval_ring_hom ⁻¹ᵁ A.basicOpen g)), ?_, ?_⟩
  · rw [← h1]
    simp only [Category.assoc]
    rw [hψ']
  · refine h_loc_4359.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp

end SchemeGeometry_7

end
