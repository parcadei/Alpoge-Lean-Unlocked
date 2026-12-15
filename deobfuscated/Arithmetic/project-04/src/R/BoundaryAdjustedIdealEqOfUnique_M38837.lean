import Mathlib
import R.SchemeResolutionProperty_M25534
import R.MemOrderAtLeastLocus_M29553
import R.MemSupportComapOfMemSupport_M42896
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsFixedSlTriple_M06201
import R.SmoothCenterHypotheses_M37205
import R.BoundaryAdjustedIdealEqOfUnique_M50169
import R.FieldExtensionPullbackCondition_M03579
import R.BoundaryIdealFactorization_M28420
import R.ExistsRootReflectionMatrix_M99844
import R.SmoothLeft_M87899
import R.IntegralLieBracketBasis_M20838
import R.FlatTerminalTowerMap_M91048
import R.EventuallySiegelFamilyEstimate_M85715
import R.FieldExtensionWithBoundary_M16094
import R.MonomialIdealFactorization_M04777
import R.ExistsBoundAfterMatrixMap_M83336
import R.SmoothPushforward_M01475
import R.SchemeIdealPrinciple_M07460
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M94005
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

abbrev base_change_projection_1 (T : SchemeOverField.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.stable_under_base_changed_endomorphism L f).scheme ⟶ T.scheme :=
  pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)

abbrev base_changed_structure_morphism (T : SchemeOverField.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.stable_under_base_changed_endomorphism L f).scheme ⟶ Spec (CommRingCat.of L) :=
  pullback.snd T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)

private theorem comap_iso_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id]
  simp

private theorem boundary_adjusted_ideal_eq_of_unique {X : Scheme.{u}} {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : MonomialIdealFactorization E I M N)
    (hu : ∀ M' N' : X.IdealSheafData, MonomialIdealFactorization E I M' N' → M = M' ∧ N = N') :
    boundary_adjusted_ideal E I = N := by
  have hex : ∃ q : X.IdealSheafData × X.IdealSheafData, MonomialIdealFactorization E I q.1 q.2 :=
    ⟨(M, N), hs⟩
  have hch : MonomialIdealFactorization E I hex.choose.1 hex.choose.2 := hex.choose_spec
  have hNN := (hu _ _ hch).2
  unfold boundary_adjusted_ideal extend_siegel_family_2
  rw [dif_pos hex]
  exact hNN.symm

private theorem scheme_with_ideal_mk_congr_3 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F) :
    SchemeOverField.mk k A p I m E = SchemeOverField.mk k A q J n F := by
  subst hp; subst hI; subst hm; subst hE; rfl

private theorem open_restriction_sequences_compatible (F : scheme_parameter_type.{u}) (B : SchemeOverField.{u})
    {W U : SchemeOverField.{u}} (h : W = U) (g : W.scheme ⟶ B.scheme) (g' : U.scheme ⟶ B.scheme)
    (hg : HEq g g')
    (hh : compatible_blowup_sequences g (F W).toBlowupSequence_1 (F B).toBlowupSequence_1) :
    compatible_blowup_sequences g' (F U).toBlowupSequence_1 (F B).toBlowupSequence_1 := by
  subst h
  have hgg := eq_of_heq hg
  subst hgg
  exact hh

theorem scheme_complexity_iso {A B : Scheme.{u}} (e : A ≅ B) : scheme_complexity A = scheme_complexity B := by
  have hh := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph
  rw [scheme_complexity_eq, scheme_complexity_eq]
  congr 1
  exact hh.topologicalKrullDim_eq

theorem normalized_gap_basis_of_iso {k : Type u} [Field k] {A B : Scheme.{u}} (e : A ≅ B)
    (s : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData)
    (h : (SchemeOverField.mk k B s J m E).theta_value_entry_nonvanishing) :
    (SchemeOverField.mk k A (e.hom ≫ s) (J.comap e.hom) m
      (E.map (fun D : B.IdealSheafData => D.comap e.hom))).theta_value_entry_nonvanishing := by
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth s := h.smooth
  have hqc : AlgebraicGeometry.QuasiCompact s := h.quasi_compact
  exact
    { charZero := h.charZero
      membership_eq := inferInstance
      sheaf_membership_identity := admissible_center_comap_iso e J h.sheaf_membership_identity
      one_le_mult := h.one_le_mult
      quasi_compact := inferInstance
      smooth := inferInstance
      scheme_compatibility := boundary_over_field_iso s e E h.scheme_compatibility }

theorem relative_diagram_condition {T : SchemeOverField.{u}} (hT : T.theta_value_entry_nonvanishing)
    {Y : Scheme.{u}} {g : Y ⟶ T.scheme} (hg : compatible_scheme_morphism T g)
    (S : RelativeSchemeDiagram T g) :
    compatible_scheme_morphism S.exists_fixed_sl_triple S.left := by
  intro B b pB rational_matrix_size_bound EB hvalid polynomial_estimate_of_embedding_weights Q a b' hpb A y
  refine hg B (b ≫ S.constant_arity_term) pB rational_matrix_size_bound EB ?_ ?_ Q a (b' ≫ S.top) ?_ A y
  · exact
      { charZero := hvalid.charZero
        membership_eq := hvalid.membership_eq
        sheaf_membership_identity := hvalid.sheaf_membership_identity
        one_le_mult := hT.one_le_mult
        quasi_compact := hvalid.quasi_compact
        smooth := hvalid.smooth
        scheme_compatibility := hvalid.scheme_compatibility }
  · rw [Category.assoc, S.comp_structure_morphism_1]
    exact polynomial_estimate_of_embedding_weights
  · exact hpb.paste_vert S.isPullback

theorem relative_field_condition_1 (hG : SmoothCenterHypotheses_1.{u}) (T : SchemeOverField.{u})
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    relative_base_change_condition T g k' q := by
  intro S E hE hV
  have : AlgebraicGeometry.Flat S.left := S.flat_left
  obtain ⟨M, N, hMN⟩ := hG.normalized_gap_factorization S.exists_fixed_sl_triple S.valid
  have hu1 : ∀ M' N' : S.underlying_scheme_1.IdealSheafData,
      MonomialIdealFactorization S.boundary S.ideal M' N' → M = M' ∧ N = N' :=
    fun M' N' h' => hG.normalized_gap_basis_compatibility S.exists_fixed_sl_triple S.valid M N M' N' hMN h'
  have h1 := monomial_factorization_comap_1 S.left hMN
  have h_loc_6335 : MonomialIdealFactorization E (S.ideal.comap S.left) (M.comap S.left)
      (N.comap S.left) := (monomial_factorization_boundary_iff hE _ _ _).1 h1
  have hu2 : ∀ M' N' : S.ambient_scheme.IdealSheafData,
      MonomialIdealFactorization E (S.ideal.comap S.left) M' N' →
        M.comap S.left = M' ∧ N.comap S.left = N' :=
    fun M' N' h' => hG.normalized_gap_basis_compatibility (S.scheme_with_boundary k' q E) hV (M.comap S.left)
      (N.comap S.left) M' N' h_loc_6335 h'
  rw [boundary_adjusted_ideal_eq_of_unique h_loc_6335 hu2, boundary_adjusted_ideal_eq_of_unique hMN hu1]

theorem relative_condition_of_smooth_centers (hG : SmoothCenterHypotheses_1.{u}) (τ : IdealSheafLocusInvariance.{u})
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat g] (hg : compatible_scheme_morphism T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    locus_invariance_condition τ T g k' q := by
  intro S h_loc_22687 E hE h_loc_11
  have : AlgebraicGeometry.Flat S.left := S.flat_left
  exact flat_pullback_ideal_condition hG.scheme_data_4 τ S.exists_fixed_sl_triple S.ambient_scheme k'
    (S.top ≫ q) S.left E h_loc_22687 hE.symm h_loc_11
    (fun B b pB polynomial_estimate_of_embedding_weights rational_matrix_size_bound EB wed_100 Q a b' hpb A z =>
      relative_diagram_condition hT hg S B b pB rational_matrix_size_bound EB wed_100 polynomial_estimate_of_embedding_weights Q a b' hpb A z)

namespace RelativeSchemeDiagram

theorem field_extension_pullback_square {T : SchemeOverField.{u}} {L : Type u} [Field L]
    {f : T.base →+* L} (S : RelativeSchemeDiagram T (base_change_projection_1 T L f)) :
    IsPullback S.left (S.top ≫ base_changed_structure_morphism T L f) S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f) := by
  have h := S.isPullback.paste_vert
    (IsPullback.of_hasPullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
  rw [S.comp_structure_morphism_1] at h
  exact h

end RelativeSchemeDiagram

theorem field_extension_ideal_condition (hG : SmoothCenterHypotheses_1.{u}) (n : ℕ)
    (F h_arg_2337 : scheme_parameter_type.{u}) (hF : IdealSequenceCertificate (fun d => d ≤ n) F h_arg_2337)
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    parameter_pullback_condition F n T (base_change_projection_1 T L f) L (base_changed_structure_morphism T L f) := by
  intro S h_loc_11950 E hE hV hd
  have h_loc_17428 : compatible_scheme_morphism T (base_change_projection_1 T L f) :=
    field_extension_pullback_condition hG T hT L f
  have hsq : IsPullback S.left (S.top ≫ base_changed_structure_morphism T L f) S.structure_morphism_to_spec
      (spec_map_of_field_hom T.base L f) := RelativeSchemeDiagram.field_extension_pullback_square S
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : S.ambient_scheme ≅ pullback S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f),
        e.hom ≫ pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f) = S.left ∧
          e.hom ≫ pullback.snd S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f) =
            S.top ≫ base_changed_structure_morphism T L f :=
    ⟨hsq.isoPullback, hsq.isoPullback_hom_fst, hsq.isoPullback_hom_snd⟩
  have h_loc_25087 : e.inv ≫ S.left = pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f) := by
    rw [← hfst, Iso.inv_hom_id_assoc]
  have h_loc_6188 : e.inv ≫ (S.top ≫ base_changed_structure_morphism T L f) =
      pullback.snd S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f) := by
    rw [← hsnd, Iso.inv_hom_id_assoc]
  have h_loc_15371 : ∀ A : S.underlying_scheme_1.IdealSheafData,
      (A.comap S.left).comap e.inv =
        A.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) := by
    intro A
    have h : (A.comap S.left).comap e.inv = A.comap (e.inv ≫ S.left) := by simp
    rw [h, h_loc_25087]
  have h_loc_13933 : (S.ideal.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))).comap e.hom
      = S.ideal.comap S.left := by
    have h : (S.ideal.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))).comap e.hom
        = S.ideal.comap (e.hom ≫ pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) := by simp
    rw [h, hfst]
  have h_loc_17653 : ∀ l : List S.underlying_scheme_1.IdealSheafData,
      List.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv)
          (List.map (fun D : S.underlying_scheme_1.IdealSheafData => D.comap S.left) l)
        = List.map (fun D : S.underlying_scheme_1.IdealSheafData =>
            D.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))) l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, h_loc_15371 a]
  have h_loc_1892 : ∀ l : List S.ambient_scheme.IdealSheafData,
      List.map (fun D : (pullback S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)).IdealSheafData =>
          D.comap e.hom) (List.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv) l)
        = l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, comap_iso_inv_hom e a]
  have h_loc_13833 : S.exists_fixed_sl_triple.dim ≤ n := le_trans S.dim_le hdim
  have h_loc_20114 : S.exists_fixed_sl_triple.admissible_scheme_with_ideal := (SchemeOverField.order_bound_iff _).mpr h_loc_11950
  have h_loc_14001 : SchemeOverField.boundary_list_relation (S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).boundary
      (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv)) := by
    have h := SchemeOverField.boundary_list_relation.map (fun D => D.comap e.inv) (by simp) hE
    rw [h_loc_17653] at h
    exact h
  have h0 := normalized_gap_basis_of_iso (k := L) e.symm (S.top ≫ base_changed_structure_morphism T L f)
    (S.ideal.comap S.left) S.mult E hV
  simp only [Iso.symm_hom] at h0
  rw [h_loc_6188, h_loc_15371 S.ideal] at h0
  have h_loc_15598 : ((S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).with_boundary
      (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv))).theta_value_entry_nonvanishing := h0
  have h_le_52 : ((S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).with_boundary
      (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv))).dim ≤ n := by
    have hde : scheme_complexity S.ambient_scheme = scheme_complexity (pullback S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) :=
      scheme_complexity_iso e
    show scheme_complexity (pullback S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) ≤ n
    rw [← hde]
    exact hd
  have h_loc_18592 : ∀ y : ↥(pullback S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)),
      ideal_order_at (S.ideal.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))) y
        ≤ (S.mult : ℕ∞) := by
    intro y
    have hy := S.left_pullback_order_le hT h_loc_17428 h_loc_11950 (e.inv y)
    have h3 : ideal_order_at ((S.ideal.comap S.left).comap e.symm.hom) y
        = ideal_order_at (S.ideal.comap S.left) (e.symm.hom y) :=
      ideal_order_open_immersion e.symm.hom _ y
    simp only [Iso.symm_hom] at h3
    rw [h_loc_15371 S.ideal] at h3
    rw [h3]
    exact hy
  have h_loc_18623 : ((S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).with_boundary
      (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv))).admissible_scheme_with_ideal :=
    (SchemeOverField.order_bound_iff _).mpr h_loc_18592
  have positive_matrix_family_data := hF.base_change S.exists_fixed_sl_triple S.valid h_loc_13833 h_loc_20114 L f
    (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv)) h_loc_14001 h_loc_15598 h_le_52 h_loc_18623
  have h_loc_16003 : ((((S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).with_boundary
        (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv))).pullback_scheme_data
        S.ambient_scheme (S.top ≫ base_changed_structure_morphism T L f) e.hom).with_boundary E)
      = S.scheme_with_boundary L (base_changed_structure_morphism T L f) E :=
    scheme_with_ideal_mk_congr_3 rfl h_loc_13933 rfl rfl
  have h_loc_18396 : SchemeOverField.boundary_list_relation
      ((((S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).with_boundary
        (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv))).pullback_scheme_data
        S.ambient_scheme (S.top ≫ base_changed_structure_morphism T L f) e.hom)).boundary E := by
    show SchemeOverField.boundary_list_relation
      (List.map (fun D : (pullback S.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)).IdealSheafData =>
        D.comap e.hom) (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv))) E
    rw [h_loc_1892]
    exact SchemeOverField.boundary_list_relation.exists_root_reflection_matrix E
  have h_loc_9067 : (((((S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).with_boundary
        (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv))).pullback_scheme_data
        S.ambient_scheme (S.top ≫ base_changed_structure_morphism T L f) e.hom)).with_boundary E).theta_value_entry_nonvanishing := by
    rw [h_loc_16003]
    exact hV
  have h_le_2497 : (((((S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).with_boundary
        (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv))).pullback_scheme_data
        S.ambient_scheme (S.top ≫ base_changed_structure_morphism T L f) e.hom)).with_boundary E).dim ≤ n := hd
  have h_loc_2192 : (((((S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).with_boundary
        (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv))).pullback_scheme_data
        S.ambient_scheme (S.top ≫ base_changed_structure_morphism T L f) e.hom)).with_boundary E).admissible_scheme_with_ideal := by
    rw [h_loc_16003]
    exact (SchemeOverField.order_bound_iff _).mpr
      (fun y => S.left_pullback_order_le hT h_loc_17428 h_loc_11950 y)
  have h_loc_13799 : AlgebraicGeometry.Smooth e.hom := inferInstance
  have h_surj_17 : AlgebraicGeometry.Surjective e.hom := inferInstance
  have hstrict := @IdealSequenceCertificate.char_zero_scheme_condition (fun d => d ≤ n) F h_arg_2337 hF
    ((S.exists_fixed_sl_triple.stable_under_base_changed_endomorphism L f).with_boundary
      (E.map (fun D : S.ambient_scheme.IdealSheafData => D.comap e.inv)))
    h_loc_15598 h_le_52 h_loc_18623 S.ambient_scheme (S.top ≫ base_changed_structure_morphism T L f) e.hom h_loc_13799 h_surj_17 hsnd E h_loc_18396
    h_loc_9067 h_le_2497 h_loc_2192
  have hres := positive_matrix_family_data.compatible_blowup_comp hstrict
  rw [hfst] at hres
  exact open_restriction_sequences_compatible F S.exists_fixed_sl_triple h_loc_16003 S.left S.left HEq.rfl hres

theorem normalized_gap_basis_field_extension (hG : SmoothCenterHypotheses_1.{u}) (τ : IdealSheafLocusInvariance.{u}) (n : ℕ)
    (F h_arg_2337 : scheme_parameter_type.{u}) (hF : IdealSequenceCertificate (fun d => d ≤ n) F h_arg_2337)
    (T : SchemeOverField.{u}) (hT : T.theta_value_entry_nonvanishing) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    FlatSchemeRule τ F n T (base_change_projection_1 T L f) L (base_changed_structure_morphism T L f) := by
  have exists_chain_preimage : AlgebraicGeometry.Flat (base_change_projection_1 T L f) :=
    inferInstanceAs
      (AlgebraicGeometry.Flat (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
  exact ⟨field_extension_ideal_condition hG n F h_arg_2337 hF T hT hdim L f, exists_chain_preimage,
    relative_condition_of_smooth_centers hG τ T hT (base_change_projection_1 T L f)
      (field_extension_pullback_condition hG T hT L f) L (base_changed_structure_morphism T L f),
    relative_field_condition_1 hG T (base_change_projection_1 T L f) L (base_changed_structure_morphism T L f),
    field_extension_pullback_condition hG T hT L f⟩

end SchemeGeometry_7

end
