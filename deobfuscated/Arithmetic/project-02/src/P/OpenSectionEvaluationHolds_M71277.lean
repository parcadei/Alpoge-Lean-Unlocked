import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



section
open CategoryTheory AlgebraicGeometry

variable {T : Scheme.{0}} {L : Type} [Field L]

lemma field_hom_is_local {L' : Type} [Field L'] (σ : L →+* L') :
    IsLocalHom (CommRingCat.ofHom σ).hom :=
  ⟨fun a ha => by
    by_contra h0
    have : a = 0 := by simpa using h0
    simp [this] at ha⟩

lemma section_has_value_iff_germ (t : Spec (.of L) ⟶ T) {V : T.Opens} (h : combine_projector_height_bounds t ∈ V)
    (g : Γ(T, V)) (z : L) :
    section_has_value t g z ↔ Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨h, e⟩⟩

lemma stalk_closed_point_germ (t : Spec (.of L) ⟶ T) {V : T.Opens} (h : combine_projector_height_bounds t ∈ V)
    (g : Γ(T, V)) :
    Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) =
      (Scheme.ΓSpecIso (.of L)).hom
        (t.appLE V ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem t h).ge g) := by
  rw [← CommRingCat.comp_apply, Scheme.germ_stalkClosedPointTo]
  simp only [Scheme.Hom.appLE, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    CommRingCat.comp_apply]
  rfl

lemma point_eq_spec_germ_comp (t : Spec (.of L) ⟶ T) {V : T.Opens} (hV : IsAffineOpen V)
    (h : combine_projector_height_bounds t ∈ V) :
    t = Spec.map (T.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo t) ≫ hV.fromSpec := by
  conv_lhs => rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk t]
  rw [← hV.fromSpecStalk_eq_fromSpecStalk h, IsAffineOpen.fromSpecStalk, Spec.map_comp,
    Category.assoc]

lemma germ_comp_closed_point_eq (t : Spec (.of L) ⟶ T) {V : T.Opens} (h : combine_projector_height_bounds t ∈ V)
    (φ : Γ(T, V) →+* L) (H : ∀ g, section_has_value t g (φ g)) :
    T.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo t = CommRingCat.ofHom φ := by
  ext g
  exact (section_has_value_iff_germ t h g _).1 (H g)

end

theorem open_section_evaluation_holds_1 : open_section_evaluation := by
  open CategoryTheory AlgebraicGeometry in
  intro _ T V L _
  refine ⟨fun t => ⟨fun h => ?_, fun L' _ σ g z hz => ?_, fun T' π V' hle g z h => ?_⟩,
    fun hV φ => ?_⟩
  · refine ⟨(T.presheaf.germ V _ h ≫ Scheme.stalkClosedPointTo t).hom, fun g => ⟨fun z => ?_, ?_⟩⟩
    · rw [section_has_value_iff_germ t h]
      rfl
    · rw [Scheme.mem_basicOpen T g (combine_projector_height_bounds t) h, ← isUnit_map_iff (Scheme.stalkClosedPointTo t).hom,
        isUnit_iff_ne_zero]
      rfl
  · obtain ⟨h, rfl⟩ := hz
    have hp : combine_projector_height_bounds (spec σ ≫ t) = combine_projector_height_bounds t := by
      have := field_hom_is_local σ
      show t ((Spec.map (CommRingCat.ofHom σ)) (IsLocalRing.closedPoint L')) = _
      rw [Spec_closedPoint]
    have h' : combine_projector_height_bounds (spec σ ≫ t) ∈ V := hp ▸ h
    have e1 := (Scheme.preimage_eq_top_of_closedPoint_mem t h).ge
    have key := Scheme.Hom.appLE_comp_appLE (spec σ) t V ⊤ ⊤ e1 (by simp)
    have nat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ)
    refine ⟨h', ?_⟩
    rw [stalk_closed_point_germ, stalk_closed_point_germ t h, ← key]
    have top : (spec σ).appLE ⊤ ⊤ (by simp) = (spec σ).appTop := by
      rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
      rfl
    rw [top, CommRingCat.comp_apply, ← CommRingCat.comp_apply (Scheme.Hom.appTop _), nat,
      CommRingCat.comp_apply]
    rfl
  · have h' : combine_projector_height_bounds (t ≫ π) ∈ V' := show π (combine_projector_height_bounds t) ∈ V' from hle h
    have e1 := (Scheme.preimage_eq_top_of_closedPoint_mem t h).ge
    have key := Scheme.Hom.appLE_comp_appLE t π V' V ⊤ hle e1
    rw [section_has_value_iff_germ t h, section_has_value_iff_germ _ h', stalk_closed_point_germ,
      stalk_closed_point_germ, ← key, CommRingCat.comp_apply]
  · let t0 : Spec (.of L) ⟶ T := Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec
    have h0 : combine_projector_height_bounds t0 ∈ V := by
      have : combine_projector_height_bounds t0 ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
      rwa [hV.range_fromSpec] at this
    have hψ : T.presheaf.germ V _ h0 ≫ Scheme.stalkClosedPointTo t0 = CommRingCat.ofHom φ := by
      have e : Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec =
          Spec.map (T.presheaf.germ V _ h0 ≫ Scheme.stalkClosedPointTo t0) ≫ hV.fromSpec :=
        point_eq_spec_germ_comp t0 hV h0
      exact (Spec.map_inj.1 ((cancel_mono _).1 e)).symm
    refine ⟨t0, fun g => ⟨h0, ?_⟩, fun t ht => ?_⟩
    · rw [← CommRingCat.comp_apply, hψ]
      rfl
    · have h := (ht 0).1
      rw [point_eq_spec_germ_comp t hV h, germ_comp_closed_point_eq t h φ ht]

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
