import Mathlib
import R.ExistsCommonNumberField_M94334
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.SupportComapIso_M93611
import R.MarkedIdealReductionOfTwoLe_M44920
import R.EventuallySiegelFamilyEstimate_M47355
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

namespace SchemeResolution

abbrev pullback_open {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) : X.Opens :=
  (Opens.map e.hom.base).obj U

private theorem subscheme_ker_le_comap_comp_ker {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker I.subschemeι
      ≤ Scheme.Hom.ker ((I.comap f.hom).subschemeι ≫ f.hom) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  exact Scheme.IdealSheafData.le_map_comap I f.hom

private theorem comap_subscheme_ker_le_comp_inv_ker {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker (I.comap f.hom).subschemeι
      ≤ Scheme.Hom.ker (I.subschemeι ≫ f.inv) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  have h : (I.comap f.hom).comap f.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have h2 := Scheme.IdealSheafData.le_map_comap (I.comap f.hom) f.inv
  rw [h] at h2
  exact h2

private theorem exists_subscheme_iso_of_iso {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    ∃ g : (I.comap f.hom).subscheme ≅ I.subscheme,
      g.hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom := by
  have hc := IsClosedImmersion.lift_fac I.subschemeι
    ((I.comap f.hom).subschemeι ≫ f.hom) (subscheme_ker_le_comap_comp_ker f I)
  have hd := IsClosedImmersion.lift_fac (I.comap f.hom).subschemeι
    (I.subschemeι ≫ f.inv) (comap_subscheme_ker_le_comp_inv_ker f I)
  set c := IsClosedImmersion.lift I.subschemeι ((I.comap f.hom).subschemeι ≫ f.hom)
    (subscheme_ker_le_comap_comp_ker f I)
  set d := IsClosedImmersion.lift (I.comap f.hom).subschemeι (I.subschemeι ≫ f.inv)
    (comap_subscheme_ker_le_comp_inv_ker f I)
  refine ⟨⟨c, d, ?_, ?_⟩, hc⟩
  · rw [← cancel_mono (I.comap f.hom).subschemeι, Category.assoc, hd, ← Category.assoc, hc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, hc, ← Category.assoc, hd,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

def comap_subscheme_iso {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap f.hom).subscheme ≅ I.subscheme :=
  (exists_subscheme_iso_of_iso f I).choose

@[reassoc]
theorem subscheme_iso_inclusion {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (comap_subscheme_iso f I).hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom :=
  (exists_subscheme_iso_of_iso f I).choose_spec

@[reassoc]
theorem restrict_iso_open_commutes {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (pullback_open e U).ι ≫ e.hom = (restrict_iso_open e U).hom ≫ U.ι := by
  rw [restrict_iso_open_hom, Scheme.Hom.resLE_comp_ι]

@[reassoc]
theorem subscheme_restrict_iso_comm {W W' : Scheme.{u}} (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) :
    (H.comap (restrict_iso_open e U).hom).subschemeι ≫ (pullback_open e U).ι ≫ e.hom
      = (comap_subscheme_iso (restrict_iso_open e U) H).hom ≫ H.subschemeι ≫ U.ι := by
  rw [restrict_iso_open_commutes, ← Category.assoc, ← subscheme_iso_inclusion, Category.assoc]

private theorem support_comap_iso {X Y : Scheme.{u}} (g : X ≅ Y) (J : Y.IdealSheafData) :
    ((J.comap g.hom).support : Set ↥X) = ⇑g.hom.base ⁻¹' (J.support : Set ↥Y) := by
  have h := order_locus_comap_iso g J 1
  rw [order_locus_one, order_locus_one] at h
  exact h

private theorem support_comap_iso_mono {X Y : Scheme.{u}} (g : X ≅ Y)
    {A B : Y.IdealSheafData} (h : (A.support : Set ↥Y) ⊆ (B.support : Set ↥Y)) :
    ((A.comap g.hom).support : Set ↥X) ⊆ ((B.comap g.hom).support : Set ↥X) := by
  rw [support_comap_iso, support_comap_iso]
  exact Set.preimage_mono h

private theorem preimage_comp_base_1 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥Z) :
    ⇑(f ≫ g).base ⁻¹' S = ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) := by
  ext x
  simp

private theorem image_irreducible_component {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) {T : Set α} (hT : T ∈ irreducibleComponents α) :
    ⇑h '' T ∈ irreducibleComponents β := by
  have h_loc_2541 : IsIrreducible (⇑h '' T) := hT.1.image _ h.continuous.continuousOn
  refine ⟨h_loc_2541, ?_⟩
  intro S hS hsub
  have h2 : ⇑h.symm '' S = ⇑h ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨h y, hy, by simp⟩
  have hpre : IsIrreducible (⇑h ⁻¹' S) := by
    rw [← h2]
    exact hS.image _ h.symm.continuous.continuousOn
  have h_mem_2282 : T ⊆ ⇑h ⁻¹' S := fun y hy => hsub ⟨y, hy, rfl⟩
  have h3 : ⇑h ⁻¹' S ⊆ T := hT.2 hpre h_mem_2282
  intro y hy
  refine ⟨h.symm y, h3 ?_, by simp⟩
  simpa using hy

private theorem restrict_iso_comap {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) :
    (A.comap e.hom).comap (pullback_open e V).ι = (A.comap V.ι).comap (restrict_iso_open e V).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, restrict_iso_open_commutes]

private theorem subscheme_comap_iso_comm {X Y : Scheme.{u}} (r : X ≅ Y) (B : Y.IdealSheafData)
    (A : Y.IdealSheafData) :
    (A.comap r.hom).comap (B.comap r.hom).subschemeι
      = (A.comap B.subschemeι).comap (comap_subscheme_iso r B).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    subscheme_iso_inclusion]

private theorem restricted_subscheme_support_transport {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : ((A.comap V.ι).support : Set ↥V.toScheme) ⊆ (B.support : Set ↥V.toScheme)) :
    (((A.comap e.hom).comap (pullback_open e V).ι).support :
        Set ↥(pullback_open e V).toScheme)
      ⊆ ((B.comap (restrict_iso_open e V).hom).support : Set ↥(pullback_open e V).toScheme) := by
  rw [restrict_iso_comap]
  exact support_comap_iso_mono (restrict_iso_open e V) h

private theorem is_open_support_restrict_iso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : IsOpen (⇑B.subschemeι.base ⁻¹' ((A.comap V.ι).support : Set ↥V.toScheme))) :
    IsOpen (⇑(B.comap (restrict_iso_open e V).hom).subschemeι.base ⁻¹'
      (((A.comap e.hom).comap (pullback_open e V).ι).support :
        Set ↥(pullback_open e V).toScheme)) := by
  rw [restrict_iso_comap, support_comap_iso (restrict_iso_open e V) (A.comap V.ι), ← preimage_comp_base_1,
    ← subscheme_iso_inclusion, preimage_comp_base_1]
  exact h.preimage (comap_subscheme_iso (restrict_iso_open e V) B).hom.continuous

private theorem subscheme_iso_preimage_eq {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (B : V.toScheme.IdealSheafData) (Mem : Set ↥Y) :
    ⇑((B.comap (restrict_iso_open e V).hom).subschemeι ≫ (pullback_open e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem)
      = ⇑(comap_subscheme_iso (restrict_iso_open e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := by
  rw [← preimage_comp_base_1, ← preimage_comp_base_1, Category.assoc, subscheme_restrict_iso_comm]

private theorem eq_none_of_map_comap_eq_none {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} (h : o.map (fun J => J.comap g.hom) = Option.none) :
    o = Option.none := by
  cases o with
  | none => rfl
  | some a => simp at h

private theorem exists_of_option_comap_some {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} {b : X.IdealSheafData}
    (h : o.map (fun J => J.comap g.hom) = Option.some b) :
    ∃ a, o = Option.some a ∧ a.comap g.hom = b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem subscheme_local_condition {W W' : Scheme.{u}} (e : W' ≅ W) (N : W.IdealSheafData)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (ControlledLocalParameters : B.subscheme.IdealSheafData)
    (h : ∀ x : ↥B.subscheme, (B.subschemeι ≫ V.ι).base x ∉ Mem →
      ∃ O : B.subscheme.Opens, x ∈ O ∧
        ControlledLocalParameters.comap O.ι = ((N.comap V.ι).comap B.subschemeι).comap O.ι)
    (x : ↥(B.comap (restrict_iso_open e V).hom).subscheme)
    (hx : ((B.comap (restrict_iso_open e V).hom).subschemeι ≫ (pullback_open e V).ι).base x
      ∉ ⇑e.hom.base ⁻¹' Mem) :
    ∃ O : (B.comap (restrict_iso_open e V).hom).subscheme.Opens, x ∈ O ∧
      (ControlledLocalParameters.comap (comap_subscheme_iso (restrict_iso_open e V) B).hom).comap O.ι =
        (((N.comap e.hom).comap (pullback_open e V).ι).comap
          (B.comap (restrict_iso_open e V).hom).subschemeι).comap O.ι := by
  have hx' : (B.subschemeι ≫ V.ι).base
      ((comap_subscheme_iso (restrict_iso_open e V) B).hom.base x) ∉ Mem := by
    intro hmem
    apply hx
    have h_mem_378 : x ∈ ⇑(comap_subscheme_iso (restrict_iso_open e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := hmem
    rw [← subscheme_iso_preimage_eq e V B Mem] at h_mem_378
    exact h_mem_378
  obtain ⟨O, h_loc_13692, hO⟩ := h ((comap_subscheme_iso (restrict_iso_open e V) B).hom.base x) hx'
  refine ⟨pullback_open (comap_subscheme_iso (restrict_iso_open e V) B) O, h_loc_13692, ?_⟩
  rw [restrict_iso_comap, restrict_iso_comap, subscheme_comap_iso_comm, restrict_iso_comap, hO]

private theorem subscheme_parameter_condition {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (ControlledLocalParameters : B.subscheme.IdealSheafData)
    (h : ∀ (T : Scheme.{u}) (f : T ≅ B.subscheme),
      MarkedIdealTransform T (f.hom ≫ B.subschemeι ≫ V.ι ≫ p) (ControlledLocalParameters.comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem))
        (((Z.comap V.ι).comap B.subschemeι).comap f.hom)) :
    MarkedIdealTransform (B.comap (restrict_iso_open e V).hom).subscheme
      ((B.comap (restrict_iso_open e V).hom).subschemeι ≫ (pullback_open e V).ι ≫ e.hom ≫ p)
      (ControlledLocalParameters.comap (comap_subscheme_iso (restrict_iso_open e V) B).hom) μ
      (⇑((B.comap (restrict_iso_open e V).hom).subschemeι ≫ (pullback_open e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem))
      (((Z.comap e.hom).comap (pullback_open e V).ι).comap
        (B.comap (restrict_iso_open e V).hom).subschemeι) := by
  have ht := h (B.comap (restrict_iso_open e V).hom).subscheme (comap_subscheme_iso (restrict_iso_open e V) B)
  rw [← subscheme_restrict_iso_comm_assoc, ← subscheme_iso_preimage_eq, ← subscheme_comap_iso_comm,
    ← restrict_iso_comap] at ht
  exact ht

theorem ideal_over_field_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (D : Y.IdealSheafData)
    (h : ideal_sheaf_over_field_condition q D) : ideal_sheaf_over_field_condition (e.hom ≫ q) (D.comap e.hom) := by
  rw [smooth_condition_iff] at h ⊢
  exact ⟨h.1.marked_ideal_transform_iso e, smooth_subscheme_of_iso q e D h.2⟩

theorem field_condition_restrict_iso {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) (h : ideal_sheaf_over_field_condition (U.ι ≫ p) H) :
    ideal_sheaf_over_field_condition ((pullback_open e U).ι ≫ e.hom ≫ p) (H.comap (restrict_iso_open e U).hom) := by
  have h' := ideal_over_field_iso (U.ι ≫ p) (restrict_iso_open e U) H h
  rwa [← Category.assoc, ← restrict_iso_open_commutes, Category.assoc] at h'

theorem admissible_center_comap_iso_1 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : is_admissible_center I) : is_admissible_center (I.comap f.hom) := by
  rw [admissible_center_iff] at h ⊢
  intro T hT hsub
  refine h (⇑f.hom.base '' T) ?_ ?_
  · exact image_irreducible_component (Scheme.homeoOfIso f) hT
  · rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ ((I.comap f.hom).support : Set ↥X) := hsub hx
    rw [support_comap_iso f I] at hx'
    exact hx'

end SchemeResolution

theorem ideal_resolution_property_holds : ideal_resolution_property_2.{u} := by
  intro k inst W p N μ Mem Z U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 h_arg_5887 h_arg_1160 W' e
  have hsupp : ∀ z' : ↥W', z' ∈ (Z.comap e.hom).support → e.hom.base z' ∈ Z.support := by
    intro z' hz'
    have h1 : z' ∈ ((Z.comap e.hom).support : Set ↥W') := hz'
    rw [SchemeResolution.support_comap_iso e Z] at h1
    exact h1
  refine MarkedIdealReduction.ten_variable_degree_induction
    (fun z' hz' => SchemeResolution.pullback_open e (U (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => hU (e.hom.base z') (hsupp z' hz'))
    (fun z' hz' => (H (e.hom.base z') (hsupp z' hz')).comap
      (restrict_iso_open e (U (e.hom.base z') (hsupp z' hz'))).hom)
    (fun z' hz' => SchemeResolution.field_condition_restrict_iso p e
      (U (e.hom.base z') (hsupp z' hz')) (H (e.hom.base z') (hsupp z' hz'))
      (hH (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => SchemeResolution.restricted_subscheme_support_transport e
      (U (e.hom.base z') (hsupp z' hz')) N (H (e.hom.base z') (hsupp z' hz'))
      (h_loc_1383 (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => SchemeResolution.restricted_subscheme_support_transport e
      (U (e.hom.base z') (hsupp z' hz')) Z (H (e.hom.base z') (hsupp z' hz'))
      (h_arg_3038 (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => (J (e.hom.base z') (hsupp z' hz')).map
      (fun ControlledLocalParameters => ControlledLocalParameters.comap (SchemeResolution.comap_subscheme_iso
        (restrict_iso_open e (U (e.hom.base z') (hsupp z' hz')))
        (H (e.hom.base z') (hsupp z' hz'))).hom))
    ?_ ?_ ?_ ?_
  · intro z' hz' hnone
    refine SchemeResolution.is_open_support_restrict_iso e (U (e.hom.base z') (hsupp z' hz')) Z
      (H (e.hom.base z') (hsupp z' hz'))
      (h_arg_14573 (e.hom.base z') (hsupp z' hz') ?_)
    exact SchemeResolution.eq_none_of_map_comap_eq_none _ hnone
  · intro z' hz' h_arg_4377 heq
    obtain ⟨ControlledLocalParameters, h_loc_7022, rfl⟩ := SchemeResolution.exists_of_option_comap_some _ heq
    exact SchemeResolution.admissible_center_comap_iso_1 _ ControlledLocalParameters
      (h_arg_14132 (e.hom.base z') (hsupp z' hz') ControlledLocalParameters h_loc_7022)
  · intro z' hz' h_arg_4377 heq x hx
    obtain ⟨ControlledLocalParameters, h_loc_7022, rfl⟩ := SchemeResolution.exists_of_option_comap_some _ heq
    exact SchemeResolution.subscheme_local_condition e N Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) ControlledLocalParameters
      (h_mem_581 (e.hom.base z') (hsupp z' hz') ControlledLocalParameters h_loc_7022) x hx
  · intro z' hz' h_arg_4377 heq
    obtain ⟨ControlledLocalParameters, h_loc_7022, rfl⟩ := SchemeResolution.exists_of_option_comap_some _ heq
    exact SchemeResolution.subscheme_parameter_condition p e Z μ Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) ControlledLocalParameters
      (h_arg_1160 (e.hom.base z') (hsupp z' hz') ControlledLocalParameters h_loc_7022)

theorem MarkedIdealTransform.marked_transform_iso {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : MarkedIdealTransform W p I m Mem Z) :
    MarkedIdealTransform W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  MarkedIdealTransform.marked_ideal_transform_iso ideal_resolution_property_holds e h

theorem MarkedIdealReduction.marked_transform_iso {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : MarkedIdealReduction W p N μ Mem Z) :
    MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  MarkedIdealReduction.marked_ideal_transform_iso ideal_resolution_property_holds e h

theorem MarkedIdealTransform.transform_compatible_with_iso {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : MarkedIdealTransform W p I m Mem Z) :
    MarkedIdealTransform W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  MarkedIdealTransform.closed_locus_iso_transport ideal_resolution_property_holds e hp h

theorem MarkedIdealReduction.transform_compatible_with_iso {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : MarkedIdealReduction W p N μ Mem Z) :
    MarkedIdealReduction W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  MarkedIdealReduction.closed_locus_iso_transport ideal_resolution_property_holds e hp h

end SchemeGeometry_7

end
