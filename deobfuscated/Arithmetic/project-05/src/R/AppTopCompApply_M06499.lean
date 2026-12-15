import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985
import R.SmoothRestriction_M20984
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.AffineCoordinatePrecomp_M25199
import R.ProjectionCompStructure_M24582
import R.SchemeResolutionCondition_M22456
import R.ReindexCompStructureMorphism_M43004
import R.OpenPolynomialMapOverBase_M36733
import R.AnalyticAtMatrixOf_M30912
import R.MemSupportComapOfMemSupport_M17658
import R.IntegralLieBracketBasis_M20838
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

noncomputable abbrev affine_parameter_space (k : Type u) [Field k] (M n : ℕ) : Scheme.{u} :=
  affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))

private theorem app_top_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ g))) s
      = (ConcreteCategory.hom (Scheme.Hom.appTop f))
        ((ConcreteCategory.hom (Scheme.Hom.appTop g)) s) := by
  have h : Scheme.Hom.appTop (f ≫ g) = Scheme.Hom.appTop g ≫ Scheme.Hom.appTop f := by
    simp [Scheme.Hom.appTop]
  rw [h]
  rfl

theorem open_polynomial_morphism_fst (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    open_polynomial_morphism k M n q F D ≫ affine_projection_left k M q = D.ι ≫ affine_projection_left k M n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, projection_comp_structure, Category.assoc, projection_comp_structure, open_polynomial_map_over_base]
  · intro i
    obtain ⟨a⟩ := i
    show (ConcreteCategory.hom (Scheme.Hom.appTop (open_polynomial_morphism k M n q F D ≫ affine_projection_left k M q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = (ConcreteCategory.hom (Scheme.Hom.appTop (D.ι ≫ affine_projection_left k M n)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
    rw [app_top_comp_apply, app_top_comp_apply, affine_coord_inl, affine_coord_inl,
      app_left_coordinate]

private theorem smooth_of_comp_open_immersion {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (i : Y ⟶ Z) [IsOpenImmersion i] (h : Smooth (f ≫ i)) : Smooth f := by
  have hsq : f ≫ i = 𝟙 X ≫ (f ≫ i) := by simp
  have hp : IsPullback f (𝟙 X) i (f ≫ i) := by
    refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk f (𝟙 X) hsq) ?_
    refine Limits.PullbackCone.IsLimit.mk _ (fun s => s.snd) (fun s => ?_) (fun s => ?_)
      (fun s m h₁ h₂ => ?_)
    · have hc : s.fst ≫ i = (s.snd ≫ f) ≫ i := by
        rw [Category.assoc]; exact s.condition
      exact ((cancel_mono i).mp hc).symm
    · simp
    · simpa using h₂
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hp.flip h

private theorem ker_subscheme_app {Z : Scheme.{u}} (I : Z.IdealSheafData)
    (V : Z.affineOpens) :
    RingHom.ker (Scheme.Hom.app I.subschemeι (V : Z.Opens)).hom = I.ideal V := by
  have hinj : Function.Injective ⇑((I.subschemeObjIso V).inv.hom) := by
    intro a b hab
    have h1 : ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom a
        = ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom b := by
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hab]
    simpa using h1
  rw [Scheme.IdealSheafData.subschemeι_app]
  ext x
  simp only [CommRingCat.hom_comp, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom]
  rw [← map_zero ((I.subschemeObjIso V).inv.hom), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem ideal_of_top_sections {Z : Scheme.{u}} [IsAffine Z]
    (J : Ideal Γ(Z, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Z⟩ = J := by
  have h := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).apply_symm_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    Scheme.IdealSheafData.equivOfIsAffine_apply] at h
  exact h

private theorem ideal_sheaf_ext_top {Z : Scheme.{u}} [IsAffine Z] {I J : Z.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top Z⟩ = J.ideal ⟨⊤, isAffineOpen_top Z⟩) : I = J := by
  have hI := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply I
  have blo_104 := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at hI blo_104
  rw [← hI, ← blo_104, h]

private theorem of_ideal_top_sup {Z : Scheme.{u}} [IsAffine Z] (I J : Ideal Γ(Z, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  refine ideal_sheaf_ext_top ?_
  simp only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, ideal_of_top_sections]

private theorem comap_span_global_sections {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (s : Set Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span s)).comap f =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop f)) '' s)) := by
  rw [Scheme.IdealSheafData.comap_of_ideal_top, Ideal.map_span]

private theorem coordinate_span_eq (k : Type u) [Field k] (m : ℕ) :
    coordinate_ideal_sheaf k m Finset.univ =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range (fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)))) := by
  rw [affine_coordinate_span, Finset.coe_univ, Set.image_univ]

private theorem ker_eq_of_ideal_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsClosedImmersion f] :
    Scheme.Hom.ker f =
      Scheme.IdealSheafData.ofIdealTop
        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f))) := by
  have : IsIso (Scheme.Hom.toImage f) := inferInstance
  have hc : Scheme.Hom.toImage f ≫ (Scheme.Hom.ker f).subschemeι = f :=
    Scheme.Hom.toImage_imageι f
  have h2 : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop (inv (Scheme.Hom.toImage f))))
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) z) = z := by
    intro z
    have hz := (app_top_comp_apply (inv (Scheme.Hom.toImage f))
      (Scheme.Hom.toImage f) z).symm
    rw [IsIso.inv_hom_id] at hz
    simpa using hz
  have hinj : Function.Injective
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) := by
    intro a b hab
    have ha := h2 a
    rw [hab, h2 b] at ha
    exact ha.symm
  have happ : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) z
      = (CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f)))
        ((CommRingCat.Hom.hom (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) z) := by
    intro z
    conv_lhs => rw [← hc]
    rw [app_top_comp_apply]
  have h_loc_8278 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) =
      RingHom.ker (CommRingCat.Hom.hom
        (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) := by
    ext z
    simp only [RingHom.mem_ker]
    rw [happ z]
    constructor
    · intro hz
      apply hinj
      rw [hz, map_zero]
    · intro hz
      rw [hz, map_zero]
  refine ideal_sheaf_ext_top ?_
  rw [ideal_of_top_sections,
    ← ker_subscheme_app (Scheme.Hom.ker f) ⟨⊤, isAffineOpen_top Y⟩]
  exact h_loc_8278.symm

private theorem coordinate_ideal_sum (k : Type u) [Field k] (c q : ℕ) :
    (coordinate_ideal_sheaf k (c + q) Finset.univ).comap
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c q) (Spec (CommRingCat.of k))).hom
      = (coordinate_ideal_sheaf k c Finset.univ).comap (affine_projection_left k c q)
        ⊔ (coordinate_ideal_sheaf k q Finset.univ).comap (affine_snd_projection k c q) := by
  have h1 : ∀ i : ULift.{u, 0} (Fin (c + q)),
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c q) (Spec (CommRingCat.of k))).hom))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = AffineSpace.coord (Spec (CommRingCat.of k)) ((ulift_fin_sum_equiv.{u} c q).symm i) := by
    intro i
    simp [affine_space_reindex_iso]
  have h2 : ∀ a : Fin c,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_projection_left k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inl a) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro a
    simp
  have h3 : ∀ b : Fin q,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_snd_projection k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inr b) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro b
    simp
  have h_loc_4613 :
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
          (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c q) (Spec (CommRingCat.of k))).hom)) ''
        Set.range (fun i : Fin (c + q) =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i))
      = (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_projection_left k c q))) ''
          Set.range (fun a : Fin c =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)))
        ∪ (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_snd_projection k c q))) ''
          Set.range (fun b : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [h1]
      rcases h_mem_2233 : ((ulift_fin_sum_equiv.{u} c q).symm (ULift.up.{u, 0} i)).down with a | b
      · refine Or.inl ⟨_, ⟨a, rfl⟩, ?_⟩
        rw [h2]
        have h_loc_5482 : ULift.up.{u, 0} (Sum.inl a : Fin c ⊕ Fin q)
            = (ulift_fin_sum_equiv.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← h_mem_2233]
        rw [h_loc_5482]
      · refine Or.inr ⟨_, ⟨b, rfl⟩, ?_⟩
        rw [h3]
        have h_loc_5482 : ULift.up.{u, 0} (Sum.inr b : Fin c ⊕ Fin q)
            = (ulift_fin_sum_equiv.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← h_mem_2233]
        rw [h_loc_5482]
    · rintro (⟨y, ⟨a, rfl⟩, rfl⟩ | ⟨y, ⟨b, rfl⟩, rfl⟩)
      · refine ⟨_, ⟨((ulift_fin_sum_equiv.{u} c q) (ULift.up.{u, 0} (Sum.inl a))).down, rfl⟩, ?_⟩
        rw [h1, h2]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
      · refine ⟨_, ⟨((ulift_fin_sum_equiv.{u} c q) (ULift.up.{u, 0} (Sum.inr b))).down, rfl⟩, ?_⟩
        rw [h1, h3]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
  rw [coordinate_span_eq, coordinate_span_eq,
    coordinate_span_eq, comap_span_global_sections, comap_span_global_sections,
    comap_span_global_sections, ← of_ideal_top_sup, ← Ideal.span_union, h_loc_4613]

theorem relative_dimension_affine_comparison (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k]
    {A A' : Scheme.{u}} [IsAffine A] [IsAffine A'] (M c n q : ℕ)
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (hρ : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M))) ρ c)
    (g : A' ⟶ A)
    (ρ' : A' ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))) [IsClosedImmersion ρ']
    (hcomm : ρ' ≫ affine_projection_left k M n = g ≫ ρ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (Δ : ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (exists_det_difference_representation : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ')) =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_projection_left k M n)))
          (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
        Ideal.span (Set.range F))
    (hD : ρ' ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤)
    (hsmooth : Smooth (open_polynomial_morphism k M n q F
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin n))) ρ' (c + q) := by
  classical
  have h_loc_15710 : IsAffine
      (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).toScheme) :=
    (isAffineOpen_top (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n)))).basicOpen Δ
  have h_loc_19213 : Scheme.Hom.ker ρ' =
      (Scheme.Hom.ker ρ).comap (affine_projection_left k M n) ⊔
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F)) := by
    rw [ker_eq_of_ideal_top ρ', exists_det_difference_representation, of_ideal_top_sup,
      ker_eq_of_ideal_top ρ, Scheme.IdealSheafData.comap_of_ideal_top]
  have h_finite_24 : (coordinate_ideal_sheaf k q Finset.univ).comap
        (open_polynomial_morphism k M n q F ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
          ≫ affine_snd_projection k M q)
      = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap
          ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι := by
    have h_loc_4613 :
        ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            (open_polynomial_morphism k M n q F
              ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ affine_snd_projection k M q))) ''
          Set.range (fun j : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
        = ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) ''
          Set.range F := by
      rw [← Set.range_comp, ← Set.range_comp]
      refine congrArg Set.range (funext fun j => ?_)
      show (ConcreteCategory.hom (Scheme.Hom.appTop
            (open_polynomial_morphism k M n q F
              ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ affine_snd_projection k M q)))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
          = (ConcreteCategory.hom (Scheme.Hom.appTop
              ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) (F j)
      rw [app_top_comp_apply, sum_projection_right_coord, app_chart_coordinate]
    rw [coordinate_span_eq, comap_span_global_sections,
      comap_span_global_sections, h_loc_4613]
  intro x
  obtain ⟨U₀, hU₀, q₀, h_arg_2938, h_arg_3060, h_arg_2301⟩ := hρ (g.base x)
  have := h_arg_2938
  have h_mem_1612 : (affine_projection_left k M n).base (ρ'.base x) ∈ U₀ := by
    have hb : (ρ' ≫ affine_projection_left k M n).base x = (g ≫ ρ).base x := by rw [hcomm]
    simpa using (hb ▸ hU₀ : _)
  have h_mem_378 : ρ'.base x ∈
      (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    have hx : x ∈ ρ' ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) := by
      rw [hD]; trivial
    exact hx
  set U : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens :=
    (affine_projection_left k M n ⁻¹ᵁ U₀) ⊓
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) with h_arg_1752
  have h_le_8462 : U ≤ (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    rw [h_arg_1752]; exact inf_le_right
  set G : U.toScheme ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
    (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).homOfLE h_le_8462 ≫
      open_polynomial_morphism k M n q F ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
    with h_loc_7129
  have h_loc_12840 : G ≫ affine_projection_left k M q = U.ι ≫ affine_projection_left k M n := by
    rw [h_loc_7129, Category.assoc, open_polynomial_morphism_fst, ← Category.assoc, Scheme.homOfLE_ι]
  have hsub : Set.range ⇑G.base ⊆ Set.range ⇑(affine_projection_left k M q ⁻¹ᵁ U₀).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨z, rfl⟩
    have hz : (G ≫ affine_projection_left k M q).base z = (U.ι ≫ affine_projection_left k M n).base z := by rw [h_loc_12840]
    have hz' : (affine_projection_left k M q).base (G.base z) = (affine_projection_left k M n).base (U.ι.base z) := by
      simpa using hz
    show (affine_projection_left k M q).base (G.base z) ∈ U₀
    rw [hz']
    have h_loc_11508 : U.ι.base z ∈ U := z.2
    exact h_loc_11508.1
  set L : U.toScheme ⟶ (affine_projection_left k M q ⁻¹ᵁ U₀).toScheme :=
    IsOpenImmersion.lift (affine_projection_left k M q ⁻¹ᵁ U₀).ι G hsub with h_loc_21268
  have h_loc_24708 : L ≫ (affine_projection_left k M q ⁻¹ᵁ U₀).ι = G :=
    IsOpenImmersion.lift_fac _ _ hsub
  have h_loc_11029 : Smooth G := by
    rw [h_loc_7129]
    have := hsmooth
    infer_instance
  have h_loc_1989 : Smooth L := by
    refine smooth_of_comp_open_immersion L (affine_projection_left k M q ⁻¹ᵁ U₀).ι ?_
    rw [h_loc_24708]; exact h_loc_11029
  set P : (affine_projection_left k M q ⁻¹ᵁ U₀).toScheme ⟶ affine_space k (ULift.{u, 0} (Fin c ⊕ Fin q)) :=
    affine_chart_morphism_2 k M q c U₀ q₀ with h_loc_20177
  have h_loc_7697 : Smooth P := smooth_affine_chart_over_base eval2_smul_of_is_homogeneous k M q c U₀ q₀ h_arg_3060
  set exists_chart_for_parameter_fiber : U.toScheme ⟶ affine_space k (ULift.{u, 0} (Fin (c + q))) :=
    L ≫ P ≫ (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} c q) (Spec (CommRingCat.of k))).hom
    with h_arg_2303
  refine ⟨U, ⟨h_mem_1612, h_mem_378⟩, exists_chart_for_parameter_fiber, ?_, ?_, ?_⟩
  · have := h_loc_1989
    have := h_loc_7697
    rw [h_arg_2303]
    infer_instance
  · rw [h_arg_2303, Category.assoc, Category.assoc,
      reindex_comp_structure_morphism, h_loc_20177, affine_projection_over_base, ← Category.assoc,
      h_loc_24708, h_loc_7129, Category.assoc, open_polynomial_map_over_base, ← Category.assoc, Scheme.homOfLE_ι]
  · have hA : (coordinate_ideal_sheaf k c Finset.univ).comap (L ≫ P ≫ affine_projection_left k c q)
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ affine_projection_left k M n) := by
      rw [h_loc_20177, ← affine_morphism_over_base k M q c U₀ q₀ h_arg_3060,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← h_arg_2301,
        restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι,
        ← Category.assoc, h_loc_24708, h_loc_12840]
    have hB : (coordinate_ideal_sheaf k q Finset.univ).comap (L ≫ P ≫ affine_snd_projection k c q)
        = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [h_loc_20177, affine_extension_snd, ← Category.assoc, h_loc_24708, h_loc_7129, Category.assoc,
        Scheme.IdealSheafData.comap_comp, h_finite_24, ← Scheme.IdealSheafData.comap_comp,
        Scheme.homOfLE_ι]
    have key : (coordinate_ideal_sheaf k (c + q) Finset.univ).comap exists_chart_for_parameter_fiber
        = (coordinate_ideal_sheaf k c Finset.univ).comap (L ≫ P ≫ affine_projection_left k c q)
          ⊔ (coordinate_ideal_sheaf k q Finset.univ).comap (L ≫ P ≫ affine_snd_projection k c q) := by
      rw [h_arg_2303, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
        coordinate_ideal_sum, Scheme.IdealSheafData.comap_sup,
        Scheme.IdealSheafData.comap_sup]
      simp only [← Scheme.IdealSheafData.comap_comp]
    have grading_compatibility_of_conjugation : restrict_ideal_sheaf (Scheme.Hom.ker ρ') U
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ affine_projection_left k M n)
          ⊔ (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [restrict_ideal_sheaf_eq_comap_1, h_loc_19213, Scheme.IdealSheafData.comap_sup,
        ← Scheme.IdealSheafData.comap_comp]
    rw [grading_compatibility_of_conjugation, key, hA, hB]

theorem scheme_condition_of_dimension_hypothesis (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u})
    (hgr : affine_chart_principle.{u}) : scheme_resolution_condition_1.{u} := by
  intro k _ _ X Y A elimination_ideal self_adjoint_lie_projection_reindex is_term_of_coordinate_selection _ _ _ _ i _ hi M c ρ _ hρ h_loc_19504 r h _ hh y
  obtain ⟨V, hyV, h_loc_11180, A', h_le_2183, h_arg_13874, h_arg_13328, h_arg_283, h_arg_10134, g, h_loc_3575, h_arg_521, j, h_arg_7745,
    h_arg_7455, n, q, h_loc_18470, σ, h_arg_14451, h_arg_5915, F, Δ, h_arg_7445, h_loc_309, h_arg_5109⟩ :=
      hgr k X Y A elimination_ideal self_adjoint_lie_projection_reindex is_term_of_coordinate_selection i hi M ρ hρ r h hh y
  have := h_arg_13874
  have := h_arg_14451
  refine ⟨V, hyV, h_loc_11180, A', h_le_2183, h_arg_13874, h_arg_13328, h_arg_283, h_arg_10134, g, h_loc_3575, h_arg_521, j, h_arg_7745, h_arg_7455,
    n, by omega, ?_⟩
  intro N hN
  obtain ⟨p, rfl⟩ : ∃ p, N = n + p := ⟨N - n, by omega⟩
  rw [show M + (n + p) = M + n + p from by omega,
    show c + (n + p - r) = c + q + p from by omega]
  have hcc : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      σ (c + q) :=
    relative_dimension_affine_comparison eval2_smul_of_is_homogeneous k M c n q ρ h_loc_19504 g σ h_arg_5915 F Δ h_arg_7445 h_loc_309 h_arg_5109
  have h_loc_17496 : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin (M + n))))
      (σ ≫ (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M n) (Spec (CommRingCat.of k))).hom)
      (c + q) :=
    relative_dimension_condition.relative_dimension_comp_iso hcc
      (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M n) (Spec (CommRingCat.of k)))
      (structure_morphism_2 k (ULift.{u, 0} (Fin (M + n))))
      (reindex_comp_structure_morphism k (ulift_fin_sum_equiv.{u} M n))
  have : IsClosedImmersion
      (σ ≫ (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  have h_loc_8010 := relative_dimension_condition.relative_dimension_reindex eval2_smul_of_is_homogeneous k
      (σ ≫ (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M n) (Spec (CommRingCat.of k))).hom) p h_loc_17496
  refine ⟨(σ ≫ (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M n) (Spec (CommRingCat.of k))).hom) ≫
      sum_left_inclusion k (M + n) p ≫
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} (M + n) p) (Spec (CommRingCat.of k))).hom,
    inferInstance, ?_, h_loc_8010⟩
  have h_loc_4400 : sum_left_inclusion k (M + n) p ≫
      (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} (M + n) p) (Spec (CommRingCat.of k))).hom ≫
        structure_morphism_2 k (ULift.{u, 0} (Fin (M + n + p)))
      = structure_morphism_2 k (ULift.{u, 0} (Fin (M + n))) := by
    rw [reindex_comp_structure_morphism, comp_structure_morphism]
  simp only [Category.assoc]
  rw [h_loc_4400, reindex_comp_structure_morphism, ← projection_comp_structure, ← Category.assoc,
    h_arg_5915, Category.assoc, hρ, h_arg_521]

end SchemeGeometry_7

end
