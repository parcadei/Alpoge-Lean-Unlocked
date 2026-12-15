import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.MatrixMeasureMulLe_M80962
import R.MarkedTransformMono_M09352
import R.MarkedIdealReductionOfTwoLe_M44920
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def ker_subscheme_iso_source {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] : (Scheme.Hom.ker f).subscheme ≅ X :=
  (asIso (Scheme.Hom.toImage f)).symm

theorem kernel_subscheme_iso_hom_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (ker_subscheme_iso_source f).hom ≫ f = (Scheme.Hom.ker f).subschemeι := by
  have key := IsIso.inv_hom_id_assoc (Scheme.Hom.toImage f) (Scheme.Hom.imageι f)
  rw [Scheme.Hom.toImage_imageι] at key
  exact key

theorem ker_subscheme_iso_inv_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] :
    (ker_subscheme_iso_source f).inv ≫ (Scheme.Hom.ker f).subschemeι = f := by
  rw [← kernel_subscheme_iso_hom_comp f, Iso.inv_hom_id_assoc]

namespace SchemeOverField

def pullback_scheme_data (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) : SchemeOverField.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  structure_morphism_to_spec := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map (fun D => D.comap h)

@[simp] theorem pullback_scheme_data_base (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_data Y q h).base = T.base := rfl

@[simp] theorem pullback_scheme_data_scheme (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_data Y q h).scheme = Y := rfl

@[simp] theorem pullback_mult (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_data Y q h).mult = T.mult := rfl

theorem pullback_structure_morphism (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_data Y q h).structure_morphism_to_spec = q := rfl

theorem pullback_scheme_data_ideal (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_data Y q h).ideal = T.ideal.comap h := rfl

theorem pullback_boundary_eq_map (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullback_scheme_data Y q h).boundary = T.boundary.map (fun D => D.comap h) := rfl

def stable_under_base_changed_endomorphism (T : SchemeOverField.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    SchemeOverField.{u} where
  base := L
  scheme := pullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)
  structure_morphism_to_spec := pullback.snd T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)
  ideal := T.ideal.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
  mult := T.mult
  boundary :=
    T.boundary.map (fun D => D.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))

@[simp] theorem field_extension_base (T : SchemeOverField.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.stable_under_base_changed_endomorphism L f).base = L := rfl

@[simp] theorem base_change_mult (T : SchemeOverField.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) : (T.stable_under_base_changed_endomorphism L f).mult = T.mult := rfl

theorem field_extension_scheme (T : SchemeOverField.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.stable_under_base_changed_endomorphism L f).scheme = pullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f) := rfl

theorem base_change_structure_morphism (T : SchemeOverField.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec = pullback.snd T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f) := rfl

theorem base_change_ideal_eq_comap (T : SchemeOverField.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.stable_under_base_changed_endomorphism L f).ideal =
      T.ideal.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) := rfl

theorem base_change_boundary (T : SchemeOverField.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.stable_under_base_changed_endomorphism L f).boundary =
      T.boundary.map
        (fun D => D.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))) := rfl

def subst (T : SchemeOverField.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (J : Y.IdealSheafData) (E : List Y.IdealSheafData) : SchemeOverField.{u} where
  base := T.base
  instField := T.instField
  scheme := Y
  structure_morphism_to_spec := q
  ideal := J
  mult := T.mult
  boundary := E

@[simp] theorem subst_base (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).base = T.base := rfl

@[simp] theorem subst_scheme (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).scheme = Y := rfl

@[simp] theorem subst_mult (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).mult = T.mult := rfl

theorem subst_structure_morphism (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).structure_morphism_to_spec = q := rfl

theorem subst_ideal (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).ideal = J := rfl

theorem subst_boundary (T : SchemeOverField.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (J : Y.IdealSheafData)
    (E : List Y.IdealSheafData) : (T.subst Y q J E).boundary = E := rfl

def with_boundary (T : SchemeOverField.{u}) (E : List T.scheme.IdealSheafData) :
    SchemeOverField.{u} where
  base := T.base
  instField := T.instField
  scheme := T.scheme
  structure_morphism_to_spec := T.structure_morphism_to_spec
  ideal := T.ideal
  mult := T.mult
  boundary := E

@[simp] theorem with_boundary_base (T : SchemeOverField.{u}) (E : List T.scheme.IdealSheafData) :
    (T.with_boundary E).base = T.base := rfl

@[simp] theorem with_boundary_scheme (T : SchemeOverField.{u}) (E : List T.scheme.IdealSheafData) :
    (T.with_boundary E).scheme = T.scheme := rfl

@[simp] theorem with_boundary_structure_morphism (T : SchemeOverField.{u})
    (E : List T.scheme.IdealSheafData) : (T.with_boundary E).structure_morphism_to_spec = T.structure_morphism_to_spec := rfl

@[simp] theorem with_boundary_ideal (T : SchemeOverField.{u}) (E : List T.scheme.IdealSheafData) :
    (T.with_boundary E).ideal = T.ideal := rfl

@[simp] theorem with_boundary_mult (T : SchemeOverField.{u}) (E : List T.scheme.IdealSheafData) :
    (T.with_boundary E).mult = T.mult := rfl

@[simp] theorem with_boundary_boundary (T : SchemeOverField.{u})
    (E : List T.scheme.IdealSheafData) : (T.with_boundary E).boundary = E := rfl

@[simp] theorem with_boundary_dim (T : SchemeOverField.{u}) (E : List T.scheme.IdealSheafData) :
    (T.with_boundary E).dim = T.dim := rfl

@[simp] theorem with_boundary_self (T : SchemeOverField.{u}) :
    T.with_boundary T.boundary = T := rfl

def transform_ideal_sheaves {X : Scheme.{u}} (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => !(@decide (D = ⊤) (Classical.propDecidable _)))

def boundary_list_relation {X : Scheme.{u}} (E E' : List X.IdealSheafData) : Prop :=
  transform_ideal_sheaves E = transform_ideal_sheaves E'

theorem boundary_relation_iff_transform_eq {X : Scheme.{u}} (E E' : List X.IdealSheafData) :
    boundary_list_relation E E' ↔ transform_ideal_sheaves E = transform_ideal_sheaves E' := Iff.rfl

theorem boundary_list_relation.exists_root_reflection_matrix {X : Scheme.{u}} (E : List X.IdealSheafData) :
    boundary_list_relation E E := rfl

theorem boundary_list_relation.symm {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : boundary_list_relation E E') : boundary_list_relation E' E := Eq.symm h

theorem boundary_list_relation.trans {X : Scheme.{u}} {E E' E'' : List X.IdealSheafData}
    (h : boundary_list_relation E E') (h' : boundary_list_relation E' E'') : boundary_list_relation E E'' := Eq.trans h h'

theorem transform_ideal_sheaves_append {X : Scheme.{u}} (A B : List X.IdealSheafData) :
    transform_ideal_sheaves (A ++ B) = transform_ideal_sheaves A ++ transform_ideal_sheaves B := by
  simp [transform_ideal_sheaves, List.filter_append]

theorem boundary_list_relation.boundary_relation_append {X : Scheme.{u}} {L₁ L₁' L₂ L₂' : List X.IdealSheafData}
    (h₁ : boundary_list_relation L₁ L₁') (h₂ : boundary_list_relation L₂ L₂') :
    boundary_list_relation (L₁ ++ L₂) (L₁' ++ L₂') := by
  have e₁ : transform_ideal_sheaves L₁ = transform_ideal_sheaves L₁' := h₁
  have e₂ : transform_ideal_sheaves L₂ = transform_ideal_sheaves L₂' := h₂
  show transform_ideal_sheaves (L₁ ++ L₂) = transform_ideal_sheaves (L₁' ++ L₂')
  rw [transform_ideal_sheaves_append, transform_ideal_sheaves_append, e₁, e₂]

private theorem transform_list_map_transform_1 {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (L : List X.IdealSheafData) :
    transform_ideal_sheaves ((transform_ideal_sheaves L).map f) = transform_ideal_sheaves (L.map f) := by
  have h_loc_23451 : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, a = ⊤ →
      ∀ M : List Z.IdealSheafData, transform_ideal_sheaves (a :: M) = transform_ideal_sheaves M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = true := by simp [ha]
    simp [transform_ideal_sheaves, hb]
  have h_loc_19110 : ∀ {Z : Scheme.{u}} {a : Z.IdealSheafData}, ¬ a = ⊤ →
      ∀ M : List Z.IdealSheafData, transform_ideal_sheaves (a :: M) = a :: transform_ideal_sheaves M := by
    intro Z a ha M
    have hb : (@decide (a = ⊤) (Classical.propDecidable (a = ⊤))) = false := by simp [ha]
    simp [transform_ideal_sheaves, hb]
  induction L with
  | nil => simp [transform_ideal_sheaves]
  | cons a L ih =>
    by_cases ha : a = ⊤
    · have period_pairing_add_left_1 : f a = ⊤ := by rw [ha]; exact hf
      rw [h_loc_23451 ha L, List.map_cons, h_loc_23451 period_pairing_add_left_1 (L.map f), ih]
    · by_cases period_pairing_add_left_1 : f a = ⊤
      · rw [h_loc_19110 ha L, List.map_cons, List.map_cons,
          h_loc_23451 period_pairing_add_left_1 ((transform_ideal_sheaves L).map f), h_loc_23451 period_pairing_add_left_1 (L.map f), ih]
      · rw [h_loc_19110 ha L, List.map_cons, List.map_cons,
          h_loc_19110 period_pairing_add_left_1 ((transform_ideal_sheaves L).map f), h_loc_19110 period_pairing_add_left_1 (L.map f), ih]

theorem boundary_list_relation.map {X Y : Scheme.{u}} (f : X.IdealSheafData → Y.IdealSheafData)
    (hf : f ⊤ = ⊤) {L L' : List X.IdealSheafData} (h : boundary_list_relation L L') :
    boundary_list_relation (L.map f) (L'.map f) := by
  have e : transform_ideal_sheaves L = transform_ideal_sheaves L' := h
  show transform_ideal_sheaves (L.map f) = transform_ideal_sheaves (L'.map f)
  rw [← transform_list_map_transform_1 f hf L, ← transform_list_map_transform_1 f hf L', e]

def boundary_transform_property : Prop :=
  ∀ (T : SchemeOverField.{u}) (E' : List T.scheme.IdealSheafData), T.theta_value_entry_nonvanishing →
    boundary_list_relation T.boundary E' → (T.with_boundary E').theta_value_entry_nonvanishing

def admissible_scheme_with_ideal (T : SchemeOverField.{u}) : Prop :=
  ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)

theorem order_bound_iff (T : SchemeOverField.{u}) :
    T.admissible_scheme_with_ideal ↔ ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞) := Iff.rfl

def finite_type_ideal_condition (T : SchemeOverField.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec) : Prop :=
  haveI : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := hft
  haveI : IsNoetherianRing T.base := inferInstance
  ideal_sheaf_order_condition T.base T.structure_morphism_to_spec T.ideal T.mult

end SchemeOverField

namespace IdealBoundarySequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def product_extension_locus (s : IdealBoundarySequence p I m E) (t : ℕ) : Set ↥(s.toBlowupSequence_1.extend_by_product t) :=
  ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toBlowupSequence_1.extend_by_product t)))

theorem mem_product_locus_iff_boundary_support (s : IdealBoundarySequence p I m E) (t : ℕ)
    (x : ↥(s.toBlowupSequence_1.extend_by_product t)) :
    x ∈ s.product_extension_locus t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.toBlowupSequence_1.extend_by_product t))) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toBlowupSequence_1.extend_by_product t))) := hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    have hx' : x ∈ ⋃ D ∈ s.boundary t, ((D.support : Set ↥(s.toBlowupSequence_1.extend_by_product t))) :=
      Set.mem_iUnion₂.mpr ⟨D, hD, hxD⟩
    exact hx'

theorem exists_boundary_containing_point (s : IdealBoundarySequence p I m E) (t : ℕ)
    (x : ↥(s.toBlowupSequence_1.extend_by_product t)) :
    x ∈ s.product_extension_locus t ↔
      ∃ i : Fin (s.boundary t).length,
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence_1.extend_by_product t)) := by
  rw [mem_product_locus_iff_boundary_support]
  constructor
  · rintro ⟨D, hD, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hD
    refine ⟨i, ?_⟩
    rw [hi]
    exact hx
  · rintro ⟨i, hx⟩
    refine ⟨(s.boundary t).get i, ?_, hx⟩
    rw [List.get_eq_getElem]
    exact List.getElem_mem i.2

def boundary_stage_locus (s : IdealBoundarySequence p I m E) (j t : ℕ) :
    Set ↥(s.toBlowupSequence_1.extend_by_product t) :=
  ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
    (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence_1.extend_by_product t))

theorem exists_other_boundary_index (s : IdealBoundarySequence p I m E) (j t : ℕ)
    (x : ↥(s.toBlowupSequence_1.extend_by_product t)) :
    x ∈ s.boundary_stage_locus j t ↔
      ∃ i : Fin (s.boundary t).length, (i : ℕ) ≠ j ∧
        x ∈ (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence_1.extend_by_product t)) := by
  constructor
  · intro hx
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence_1.extend_by_product t)) := hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    have hx' : x ∈ ⋃ (i : Fin (s.boundary t).length) (_ : (i : ℕ) ≠ j),
        (((s.boundary t).get i).support : Set ↥(s.toBlowupSequence_1.extend_by_product t)) :=
      Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩
    exact hx'

theorem boundary_stage_locus_subset_product_locus (s : IdealBoundarySequence p I m E) (j t : ℕ) :
    s.boundary_stage_locus j t ⊆ s.product_extension_locus t := by
  intro x hx
  obtain ⟨i, _, hxi⟩ := (exists_other_boundary_index s j t x).mp hx
  exact (exists_boundary_containing_point s t x).mpr ⟨i, hxi⟩

end IdealBoundarySequence

structure MarkedReductionCertificate (P : ℕ → Prop) (A B : scheme_parameter_type.{u}) : Prop where
  cert : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    ∀ i, i < (A T).toBlowupSequence_1.length →
      MarkedIdealTransform ((A T).toBlowupSequence_1.extend_by_product i) ((A T).boundary_structure_morphism i) ((A T).ideal i) T.mult
        ((A T).product_extension_locus i) ((A T).toBlowupSequence_1.center i)
  dimension_reduction_eq : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    T.boundary = [] → T.admissible_scheme_with_ideal →
    (A T).toBlowupSequence_1.isomorphic_blowup_sequences (B T).toBlowupSequence_1
  base_change : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
      compatible_blowup_sequences (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
        (A ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1 (A T).toBlowupSequence_1
  char_zero_scheme_condition_3 : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
      scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
        (A ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1 (A T).toBlowupSequence_1
  center_nonempty : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    ∀ i, i < (A T).toBlowupSequence_1.length →
      (((A T).toBlowupSequence_1.center i).support : Set ↥((A T).toBlowupSequence_1.extend_by_product i)).Nonempty
  smooth_scheme_of_char_zero : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → (A T).boundary_sequence_admissible_1
  char_zero_scheme_condition_2 : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
    ∀ E' : List Y.IdealSheafData,
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
      ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.pullback_scheme_data Y q h).with_boundary E').dim →
      compatible_blowup_sequences h (A ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1
        (A T).toBlowupSequence_1
  char_zero_scheme_condition : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structure_morphism_to_spec = q →
    ∀ E' : List Y.IdealSheafData,
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
      ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.pullback_scheme_data Y q h).with_boundary E').dim →
      scheme_data_compatible h (A ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1
        (A T).toBlowupSequence_1
  scheme_with_ideal_condition_1 : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    order_at_least_locus T.ideal T.mult = ∅ → (A T).toBlowupSequence_1.length = 0

theorem marked_reduction_of_forall_not (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : scheme_parameter_type.{u}) : MarkedReductionCertificate P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem MarkedReductionCertificate.mono {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : MarkedReductionCertificate P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    MarkedReductionCertificate Q A B := by
  constructor
  · intro T hV hQ
    exact hs.cert T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.dimension_reduction_eq T hV (hQP _ hQ)
  · intro T hV hQ L _ _ f E' h_loc_14001 hV' hQ'
    exact hs.base_change T hV (hQP _ hQ) L f E' h_loc_14001 hV' (hQP _ hQ')
  · intro T hV hQ L _ _ f E' h_loc_14001 hV' hQ'
    exact hs.char_zero_scheme_condition_3 T hV (hQP _ hQ) L f E' h_loc_14001 hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.center_nonempty T hV (hQP _ hQ)
  · intro T hV hQ
    exact hs.smooth_scheme_of_char_zero T hV (hQP _ hQ)
  · intro T hV hQ Y q h _ hq E' h_loc_14001 hV' hQ'
    exact hs.char_zero_scheme_condition_2 T hV (hQP _ hQ) Y q h hq E' h_loc_14001 hV' (hQP _ hQ')
  · intro T hV hQ Y q h _ _ hq E' h_loc_14001 hV' hQ'
    exact hs.char_zero_scheme_condition T hV (hQP _ hQ) Y q h hq E' h_loc_14001 hV' (hQP _ hQ')
  · intro T hV hQ
    exact hs.scheme_with_ideal_condition_1 T hV (hQP _ hQ)

theorem MarkedReductionCertificate.marked_reduction_smooth_pullback {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : MarkedReductionCertificate P A B) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (hV' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (hP' : P (T.pullback_scheme_data Y q h).dim) :
    compatible_blowup_sequences h (A (T.pullback_scheme_data Y q h)).toBlowupSequence_1 (A T).toBlowupSequence_1 :=
  hs.char_zero_scheme_condition_2 T hV hP Y q h hq (T.pullback_scheme_data Y q h).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) hV' hP'

theorem MarkedReductionCertificate.smooth_pullback_dimension_property {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : MarkedReductionCertificate P A B) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (hV' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (hP' : P (T.pullback_scheme_data Y q h).dim) :
    scheme_data_compatible h (A (T.pullback_scheme_data Y q h)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.char_zero_scheme_condition T hV hP Y q h hq (T.pullback_scheme_data Y q h).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) hV' hP'

theorem MarkedReductionCertificate.base_change_dimension_property {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : MarkedReductionCertificate P A B) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) (hP' : P (T.stable_under_base_changed_endomorphism L f).dim) :
    compatible_blowup_sequences (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (A (T.stable_under_base_changed_endomorphism L f)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.base_change T hV hP L f (T.stable_under_base_changed_endomorphism L f).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) hV' hP'

theorem MarkedReductionCertificate.normalized_basis_field_extension {P : ℕ → Prop}
    {A B : scheme_parameter_type.{u}} (hs : MarkedReductionCertificate P A B) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) (hP' : P (T.stable_under_base_changed_endomorphism L f).dim) :
    scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (A (T.stable_under_base_changed_endomorphism L f)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.char_zero_scheme_condition_3 T hV hP L f (T.stable_under_base_changed_endomorphism L f).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) hV' hP'

structure OrderLocusInduction (P : ℕ → Prop) (A B : scheme_parameter_type.{u}) : Prop
    extends MarkedReductionCertificate P A B where
  gap_basis_of_dimension_property : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    order_at_least_locus ((A T).ideal (A T).toBlowupSequence_1.length) T.mult = ∅
  boundary_of_dimension_property : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
    ∀ t, t < (A T).toBlowupSequence_1.length →
      ∃ J : ((A T).toBlowupSequence_1.extend_by_product t).IdealSheafData,
        is_admissible_center J ∧
        (∀ x : ↥((A T).toBlowupSequence_1.extend_by_product t), x ∉ (A T).product_extension_locus t →
          ∃ V : ((A T).toBlowupSequence_1.extend_by_product t).Opens, x ∈ V ∧
            J.comap V.ι = ((A T).ideal t).comap V.ι) ∧
        MarkedIdealTransform ((A T).toBlowupSequence_1.extend_by_product t) ((A T).boundary_structure_morphism t) J T.mult
          ((A T).product_extension_locus t) ((A T).toBlowupSequence_1.center t)

theorem order_locus_induction_of_forall_not (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : scheme_parameter_type.{u}) : OrderLocusInduction P A B :=
  ⟨marked_reduction_of_forall_not P hP A B,
    fun T _ hd => absurd hd (hP T.dim),
    fun T _ hd => absurd hd (hP T.dim)⟩

theorem OrderLocusInduction.mono {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : OrderLocusInduction P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    OrderLocusInduction Q A B :=
  ⟨hs.toMarkedReductionCertificate.mono Q hQP,
    fun T hV hQ => hs.gap_basis_of_dimension_property T hV (hQP _ hQ),
    fun T hV hQ => hs.boundary_of_dimension_property T hV (hQP _ hQ)⟩

structure IdealSequenceCertificate (P : ℕ → Prop) (A B : scheme_parameter_type.{u}) : Prop where
  cert : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal →
    ∀ i, i < (A T).toBlowupSequence_1.length →
      MarkedIdealReduction ((A T).toBlowupSequence_1.extend_by_product i) ((A T).boundary_structure_morphism i) ((A T).ideal i) T.mult
        ((A T).product_extension_locus i) ((A T).toBlowupSequence_1.center i)
  base_change : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').admissible_scheme_with_ideal →
      compatible_blowup_sequences (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
        (A ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1 (A T).toBlowupSequence_1
  char_zero_scheme_condition_3 : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').admissible_scheme_with_ideal →
      scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
        (A ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1 (A T).toBlowupSequence_1
  pushforward : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal →
    T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structure_morphism_to_spec = q →
      ideal_sheaf_over_field_condition T.structure_morphism_to_spec (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).theta_value_entry_nonvanishing →
      (T.subst Y q J ([] : List Y.IdealSheafData)).dim < T.dim →
      T.ideal = ideal_sheaf_image_1 e J →
      blowup_sequences_compatible e (B (T.subst Y q J ([] : List Y.IdealSheafData))).toBlowupSequence_1
        (A T).toBlowupSequence_1
  order_le : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal →
    ∀ i, i ≤ (A T).toBlowupSequence_1.length →
      ∀ x : ↥((A T).toBlowupSequence_1.extend_by_product i), ideal_order_at ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal →
    ∀ i, i < (A T).toBlowupSequence_1.length →
      (((A T).toBlowupSequence_1.center i).support : Set ↥((A T).toBlowupSequence_1.extend_by_product i)).Nonempty
  smooth_scheme_of_char_zero : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal → (A T).boundary_sequence_admissible_1
  char_zero_scheme_condition_2 : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
    ∀ E' : List Y.IdealSheafData,
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
      ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.pullback_scheme_data Y q h).with_boundary E').dim →
      ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal →
      compatible_blowup_sequences h (A ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1
        (A T).toBlowupSequence_1
  char_zero_scheme_condition : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structure_morphism_to_spec = q →
    ∀ E' : List Y.IdealSheafData,
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
      ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.pullback_scheme_data Y q h).with_boundary E').dim →
      ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal →
      scheme_data_compatible h (A ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1
        (A T).toBlowupSequence_1
  scheme_with_ideal_condition_1 : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim → T.admissible_scheme_with_ideal →
    order_at_least_locus T.ideal T.mult = ∅ → (A T).toBlowupSequence_1.length = 0

theorem ideal_sequence_certificate_of_forall_not (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A B : scheme_parameter_type.{u}) : IdealSequenceCertificate P A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem IdealSequenceCertificate.mono {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : IdealSequenceCertificate P A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IdealSequenceCertificate Q A B := by
  constructor
  · intro T hV hQ hO
    exact hs.cert T hV (hQP _ hQ) hO
  · intro T hV hQ hO L _ _ f E' h_loc_14001 hV' hQ' h_loc_12522
    exact hs.base_change T hV (hQP _ hQ) hO L f E' h_loc_14001 hV' (hQP _ hQ') h_loc_12522
  · intro T hV hQ hO L _ _ f E' h_loc_14001 hV' hQ' h_loc_12522
    exact hs.char_zero_scheme_condition_3 T hV (hQP _ hQ) hO L f E' h_loc_14001 hV' (hQP _ hQ') h_loc_12522
  · intro T hV hQ hO hb hm Y q e _ hq module_condition_of_valuation_and_aut J hV' hdim local_valuation_transfer_of_variable_family
    exact hs.pushforward T hV (hQP _ hQ) hO hb hm Y q e hq module_condition_of_valuation_and_aut J hV' hdim local_valuation_transfer_of_variable_family
  · intro T hV hQ hO
    exact hs.order_le T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.center_nonempty T hV (hQP _ hQ) hO
  · intro T hV hQ hO
    exact hs.smooth_scheme_of_char_zero T hV (hQP _ hQ) hO
  · intro T hV hQ hO Y q h _ hq E' h_loc_14001 hV' hQ' h_loc_12522
    exact hs.char_zero_scheme_condition_2 T hV (hQP _ hQ) hO Y q h hq E' h_loc_14001 hV' (hQP _ hQ') h_loc_12522
  · intro T hV hQ hO Y q h _ _ hq E' h_loc_14001 hV' hQ' h_loc_12522
    exact hs.char_zero_scheme_condition T hV (hQP _ hQ) hO Y q h hq E' h_loc_14001 hV' (hQP _ hQ') h_loc_12522
  · intro T hV hQ hO
    exact hs.scheme_with_ideal_condition_1 T hV (hQP _ hQ) hO

theorem IdealSequenceCertificate.marked_reduction_smooth_pullback {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : IdealSequenceCertificate P A B) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (hO : T.admissible_scheme_with_ideal) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (hV' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (hP' : P (T.pullback_scheme_data Y q h).dim)
    (h_loc_12522 : (T.pullback_scheme_data Y q h).admissible_scheme_with_ideal) :
    compatible_blowup_sequences h (A (T.pullback_scheme_data Y q h)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.char_zero_scheme_condition_2 T hV hP hO Y q h hq (T.pullback_scheme_data Y q h).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) hV' hP' h_loc_12522

theorem IdealSequenceCertificate.smooth_pullback_dimension_property {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : IdealSequenceCertificate P A B) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (hO : T.admissible_scheme_with_ideal) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.structure_morphism_to_spec = q)
    (hV' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (hP' : P (T.pullback_scheme_data Y q h).dim)
    (h_loc_12522 : (T.pullback_scheme_data Y q h).admissible_scheme_with_ideal) :
    scheme_data_compatible h (A (T.pullback_scheme_data Y q h)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.char_zero_scheme_condition T hV hP hO Y q h hq (T.pullback_scheme_data Y q h).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) hV' hP' h_loc_12522

theorem IdealSequenceCertificate.base_change_dimension_property {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : IdealSequenceCertificate P A B) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (hO : T.admissible_scheme_with_ideal) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) (hP' : P (T.stable_under_base_changed_endomorphism L f).dim)
    (h_loc_12522 : (T.stable_under_base_changed_endomorphism L f).admissible_scheme_with_ideal) :
    compatible_blowup_sequences (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (A (T.stable_under_base_changed_endomorphism L f)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.base_change T hV hP hO L f (T.stable_under_base_changed_endomorphism L f).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) hV' hP' h_loc_12522

theorem IdealSequenceCertificate.normalized_basis_field_extension {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : IdealSequenceCertificate P A B) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (hO : T.admissible_scheme_with_ideal) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) (hP' : P (T.stable_under_base_changed_endomorphism L f).dim)
    (h_loc_12522 : (T.stable_under_base_changed_endomorphism L f).admissible_scheme_with_ideal) :
    scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (A (T.stable_under_base_changed_endomorphism L f)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.char_zero_scheme_condition_3 T hV hP hO L f (T.stable_under_base_changed_endomorphism L f).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) hV' hP' h_loc_12522

structure BoundaryBaseChangeCompatibility (P : ℕ → Prop) (j : ℕ) (A B : scheme_parameter_type.{u}) : Prop where
  base_change : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), P T.dim → T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
      E'.take (j + 1) = (T.stable_under_base_changed_endomorphism L f).boundary.take (j + 1) →
    ∀ hV' : ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing,
      P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').admissible_scheme_with_ideal →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').finite_type_ideal_condition hV'.membership_eq →
      j < ((T.stable_under_base_changed_endomorphism L f).with_boundary E').boundary.length →
      compatible_blowup_sequences (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
        (A ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1 (A T).toBlowupSequence_1
  char_zero_scheme_condition_3 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), P T.dim → T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → j < T.boundary.length →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
      E'.take (j + 1) = (T.stable_under_base_changed_endomorphism L f).boundary.take (j + 1) →
    ∀ hV' : ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing,
      P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').admissible_scheme_with_ideal →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').finite_type_ideal_condition hV'.membership_eq →
      j < ((T.stable_under_base_changed_endomorphism L f).with_boundary E').boundary.length →
      scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
        (A ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1 (A T).toBlowupSequence_1
  order_le : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), P T.dim → T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → j < T.boundary.length →
    ∀ i, i ≤ (A T).toBlowupSequence_1.length →
      ∀ x : ↥((A T).toBlowupSequence_1.extend_by_product i), ideal_order_at ((A T).ideal i) x ≤ (T.mult : ℕ∞)
  center_nonempty : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), P T.dim → T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → j < T.boundary.length →
    ∀ i, i < (A T).toBlowupSequence_1.length →
      (((A T).toBlowupSequence_1.center i).support : Set ↥((A T).toBlowupSequence_1.extend_by_product i)).Nonempty
  pushforward : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), P T.dim → T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ hj : j < T.boundary.length, T.mult = 1 →
    ∀ J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData,
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).theta_value_entry_nonvanishing →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).dim < T.dim →
      T.ideal = ideal_sheaf_image_1 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      blowup_sequences_compatible (T.boundary.get ⟨j, hj⟩).subschemeι
        (B (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
            ((T.boundary.eraseIdx j).map
              (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)))).toBlowupSequence_1
        (A T).toBlowupSequence_1
  shape : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), P T.dim → T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ hj : j < T.boundary.length,
    ∃ (D : ∀ t : ℕ, ((A T).toBlowupSequence_1.extend_by_product t).IdealSheafData) (b : Bool),
      (∀ t ≤ (A T).toBlowupSequence_1.length, ideal_sheaf_over_field_condition ((A T).boundary_structure_morphism t) (D t)) ∧
      D 0 = (T.boundary.get ⟨j, hj⟩).comap (A T).toBlowupSequence_1.isoZero.hom ∧
      (∀ t < (A T).toBlowupSequence_1.length,
        (((A T).toBlowupSequence_1.center t).support : Set ↥((A T).toBlowupSequence_1.extend_by_product t)) ⊆
          (((D t).support : Set ↥((A T).toBlowupSequence_1.extend_by_product t)))) ∧
      (b = true →
        0 < (A T).toBlowupSequence_1.length ∧
        IsOpen ((D 0).subschemeι.base ⁻¹'
          ((((A T).toBlowupSequence_1.center 0).support : Set ↥((A T).toBlowupSequence_1.extend_by_product 0)))) ∧
        D 1 = (D 0).comap ((A T).toBlowupSequence_1.transition_map 0)) ∧
      (∀ t < (A T).toBlowupSequence_1.length, ¬ (b = true ∧ t = 0) →
        D (t + 1) = transform_ideal_sheaf ((A T).toBlowupSequence_1.transition_map t)
          ((A T).toBlowupSequence_1.center t) (D t)) ∧
      (order_at_least_locus (A T).boundary_product_ideal T.mult ∩
        (((D (A T).toBlowupSequence_1.length).support :
          Set ↥((A T).toBlowupSequence_1.extend_by_product (A T).toBlowupSequence_1.length)))) = ∅ ∧
      (∀ t < (A T).toBlowupSequence_1.length, ¬ (b = true ∧ t = 0) →
        ∃ J : (D t).subscheme.IdealSheafData,
          is_admissible_center J ∧
          (∀ x : ↥(D t).subscheme,
            (D t).subschemeι.base x ∉ (A T).boundary_stage_locus j t →
            ∃ V : (D t).subscheme.Opens, x ∈ V ∧
              J.comap V.ι = (((A T).ideal t).comap (D t).subschemeι).comap V.ι) ∧
          MarkedIdealTransform (D t).subscheme ((D t).subschemeι ≫ (A T).boundary_structure_morphism t) J T.mult
            ((D t).subschemeι.base ⁻¹' (A T).boundary_stage_locus j t)
            (((A T).toBlowupSequence_1.center t).comap (D t).subschemeι))
  char_zero_scheme_condition_2 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), P T.dim → T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
    ∀ E' : List Y.IdealSheafData,
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
      E'.take (j + 1) = (T.pullback_scheme_data Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing,
      P ((T.pullback_scheme_data Y q h).with_boundary E').dim →
      ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal →
      ((T.pullback_scheme_data Y q h).with_boundary E').finite_type_ideal_condition hV'.membership_eq →
      j < ((T.pullback_scheme_data Y q h).with_boundary E').boundary.length →
      compatible_blowup_sequences h (A ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1
        (A T).toBlowupSequence_1
  char_zero_scheme_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), P T.dim → T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → j < T.boundary.length →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.structure_morphism_to_spec = q →
    ∀ E' : List Y.IdealSheafData,
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q h).boundary E' →
      E'.take (j + 1) = (T.pullback_scheme_data Y q h).boundary.take (j + 1) →
    ∀ hV' : ((T.pullback_scheme_data Y q h).with_boundary E').theta_value_entry_nonvanishing,
      P ((T.pullback_scheme_data Y q h).with_boundary E').dim →
      ((T.pullback_scheme_data Y q h).with_boundary E').admissible_scheme_with_ideal →
      ((T.pullback_scheme_data Y q h).with_boundary E').finite_type_ideal_condition hV'.membership_eq →
      j < ((T.pullback_scheme_data Y q h).with_boundary E').boundary.length →
      scheme_data_compatible h (A ((T.pullback_scheme_data Y q h).with_boundary E')).toBlowupSequence_1
        (A T).toBlowupSequence_1
  scheme_with_ideal_condition_1 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), P T.dim →
    T.admissible_scheme_with_ideal → T.finite_type_ideal_condition hV.membership_eq → j < T.boundary.length →
    order_at_least_locus T.ideal T.mult = ∅ → (A T).toBlowupSequence_1.length = 0

theorem boundary_base_change_of_forall_not (P : ℕ → Prop) (hP : ∀ n, ¬ P n) (j : ℕ)
    (A B : scheme_parameter_type.{u}) : BoundaryBaseChangeCompatibility P j A B := by
  constructor <;> exact fun T _ hd => absurd hd (hP T.dim)

theorem BoundaryBaseChangeCompatibility.mono {P : ℕ → Prop} {j : ℕ} {A B : scheme_parameter_type.{u}}
    (hs : BoundaryBaseChangeCompatibility P j A B) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    BoundaryBaseChangeCompatibility Q j A B := by
  constructor
  · intro T hV hQ hO hD hj L _ _ f E' h_loc_14001 h_arg_1615 hV' hQ' h_loc_12522 hD' hj'
    exact hs.base_change T hV (hQP _ hQ) hO hD hj L f E' h_loc_14001 h_arg_1615 hV' (hQP _ hQ') h_loc_12522 hD' hj'
  · intro T hV hQ hO hD hj L _ _ f E' h_loc_14001 h_arg_1615 hV' hQ' h_loc_12522 hD' hj'
    exact hs.char_zero_scheme_condition_3 T hV (hQP _ hQ) hO hD hj L f E' h_loc_14001 h_arg_1615 hV' (hQP _ hQ') h_loc_12522
      hD' hj'
  · intro T hV hQ hO hD hj
    exact hs.order_le T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj
    exact hs.center_nonempty T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj hm J hV' hdim local_valuation_transfer_of_variable_family
    exact hs.pushforward T hV (hQP _ hQ) hO hD hj hm J hV' hdim local_valuation_transfer_of_variable_family
  · intro T hV hQ hO hD hj
    exact hs.shape T hV (hQP _ hQ) hO hD hj
  · intro T hV hQ hO hD hj Y q h _ hq E' h_loc_14001 h_arg_1615 hV' hQ' h_loc_12522 hD' hj'
    exact hs.char_zero_scheme_condition_2 T hV (hQP _ hQ) hO hD hj Y q h hq E' h_loc_14001 h_arg_1615 hV' (hQP _ hQ')
      h_loc_12522 hD' hj'
  · intro T hV hQ hO hD hj Y q h _ _ hq E' h_loc_14001 h_arg_1615 hV' hQ' h_loc_12522 hD' hj'
    exact hs.char_zero_scheme_condition T hV (hQP _ hQ) hO hD hj Y q h hq E' h_loc_14001 h_arg_1615 hV'
      (hQP _ hQ') h_loc_12522 hD' hj'
  · intro T hV hQ hO hD hj hcs
    exact hs.scheme_with_ideal_condition_1 T hV (hQP _ hQ) hO hD hj hcs

theorem BoundaryBaseChangeCompatibility.marked_reduction_smooth_pullback {P : ℕ → Prop} {j : ℕ}
    {A B : scheme_parameter_type.{u}} (hs : BoundaryBaseChangeCompatibility P j A B) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim) (hO : T.admissible_scheme_with_ideal)
    (hD : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (hV' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (hP' : P (T.pullback_scheme_data Y q h).dim)
    (h_loc_12522 : (T.pullback_scheme_data Y q h).admissible_scheme_with_ideal)
    (hD' : (T.pullback_scheme_data Y q h).finite_type_ideal_condition hV'.membership_eq)
    (hj' : j < (T.pullback_scheme_data Y q h).boundary.length) :
    compatible_blowup_sequences h (A (T.pullback_scheme_data Y q h)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.char_zero_scheme_condition_2 T hV hP hO hD hj Y q h hq (T.pullback_scheme_data Y q h).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) rfl hV' hP' h_loc_12522 hD' hj'

theorem BoundaryBaseChangeCompatibility.smooth_pullback_dimension_property {P : ℕ → Prop} {j : ℕ}
    {A B : scheme_parameter_type.{u}} (hs : BoundaryBaseChangeCompatibility P j A B) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim) (hO : T.admissible_scheme_with_ideal)
    (hD : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h] (hq : h ≫ T.structure_morphism_to_spec = q)
    (hV' : (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing) (hP' : P (T.pullback_scheme_data Y q h).dim)
    (h_loc_12522 : (T.pullback_scheme_data Y q h).admissible_scheme_with_ideal)
    (hD' : (T.pullback_scheme_data Y q h).finite_type_ideal_condition hV'.membership_eq)
    (hj' : j < (T.pullback_scheme_data Y q h).boundary.length) :
    scheme_data_compatible h (A (T.pullback_scheme_data Y q h)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.char_zero_scheme_condition T hV hP hO hD hj Y q h hq (T.pullback_scheme_data Y q h).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) rfl hV' hP' h_loc_12522 hD' hj'

theorem BoundaryBaseChangeCompatibility.base_change_dimension_property {P : ℕ → Prop} {j : ℕ}
    {A B : scheme_parameter_type.{u}} (hs : BoundaryBaseChangeCompatibility P j A B) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim) (hO : T.admissible_scheme_with_ideal)
    (hD : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) (hP' : P (T.stable_under_base_changed_endomorphism L f).dim)
    (h_loc_12522 : (T.stable_under_base_changed_endomorphism L f).admissible_scheme_with_ideal)
    (hD' : (T.stable_under_base_changed_endomorphism L f).finite_type_ideal_condition hV'.membership_eq)
    (hj' : j < (T.stable_under_base_changed_endomorphism L f).boundary.length) :
    compatible_blowup_sequences (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (A (T.stable_under_base_changed_endomorphism L f)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.base_change T hV hP hO hD hj L f (T.stable_under_base_changed_endomorphism L f).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) rfl hV' hP' h_loc_12522 hD' hj'

theorem BoundaryBaseChangeCompatibility.normalized_basis_field_extension {P : ℕ → Prop} {j : ℕ}
    {A B : scheme_parameter_type.{u}} (hs : BoundaryBaseChangeCompatibility P j A B) (T : SchemeOverField.{u})
    (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim) (hO : T.admissible_scheme_with_ideal)
    (hD : T.finite_type_ideal_condition hV.membership_eq) (hj : j < T.boundary.length)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hV' : (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) (hP' : P (T.stable_under_base_changed_endomorphism L f).dim)
    (h_loc_12522 : (T.stable_under_base_changed_endomorphism L f).admissible_scheme_with_ideal)
    (hD' : (T.stable_under_base_changed_endomorphism L f).finite_type_ideal_condition hV'.membership_eq)
    (hj' : j < (T.stable_under_base_changed_endomorphism L f).boundary.length) :
    scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (A (T.stable_under_base_changed_endomorphism L f)).toBlowupSequence_1 (A T).toBlowupSequence_1 := by
  exact hs.char_zero_scheme_condition_3 T hV hP hO hD hj L f (T.stable_under_base_changed_endomorphism L f).boundary
    (SchemeOverField.boundary_list_relation.exists_root_reflection_matrix _) rfl hV' hP' h_loc_12522 hD' hj'

structure IdealSheafShiftPrinciple (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u}) : Prop where
  shift : ∀ (T : SchemeOverField.{u}), P T.dim → T.admissible_scheme_with_ideal →
    ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec, T.finite_type_ideal_condition hft →
    ∀ (E₁ E₂ E₁' E₂' : List T.scheme.IdealSheafData) (D : T.scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation E₁ E₁' → SchemeOverField.boundary_list_relation E₂ E₂' →
      (T.with_boundary (E₁ ++ D :: E₂)).theta_value_entry_nonvanishing →
      (T.with_boundary (E₁' ++ D :: E₂')).theta_value_entry_nonvanishing →
      ((A E₁.length) (T.with_boundary (E₁ ++ D :: E₂))).toBlowupSequence_1.isomorphic_blowup_sequences
        ((A E₁'.length) (T.with_boundary (E₁' ++ D :: E₂'))).toBlowupSequence_1

theorem ideal_sheaf_shift_of_forall_not (P : ℕ → Prop) (hP : ∀ n, ¬ P n)
    (A : ℕ → scheme_parameter_type.{u}) : IdealSheafShiftPrinciple P A := by
  constructor
  exact fun T hd => absurd hd (hP T.dim)

theorem IdealSheafShiftPrinciple.mono {P : ℕ → Prop} {A : ℕ → scheme_parameter_type.{u}}
    (hs : IdealSheafShiftPrinciple P A) (Q : ℕ → Prop) (hQP : ∀ n, Q n → P n) :
    IdealSheafShiftPrinciple Q A := by
  refine ⟨?_⟩
  intro T h_loc_7783 hO hft hD E₁ E₂ E₁' E₂' D h_arg_3497 h_loc_18396 hV hV'
  exact hs.shift T (hQP _ h_loc_7783) hO hft hD E₁ E₂ E₁' E₂' D h_arg_3497 h_loc_18396 hV hV'

def admissible_center_on_locus (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∃ q : W ⟶ Spec (CommRingCat.of k), MarkedIdealTransform W q I m Mem Z

theorem transform_condition_iff_exists_structure_map (k : Type u) [Field k] (W : Scheme.{u}) (I : W.IdealSheafData)
    (m : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData) :
    admissible_center_on_locus k W I m Mem Z ↔
      ∃ q : W ⟶ Spec (CommRingCat.of k), MarkedIdealTransform W q I m Mem Z := Iff.rfl

theorem transform_condition_of_marked_transform {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : MarkedIdealTransform W q I m Mem Z) : admissible_center_on_locus k W I m Mem Z :=
  ⟨q, h⟩

theorem transform_condition_of_support_subset {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    admissible_center_on_locus k W I m Mem Z :=
  ⟨q, MarkedIdealTransform.h_arg_5733 h⟩

theorem transform_condition_of_two_le {k : Type u} [Field k] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) : admissible_center_on_locus k W I m Mem Z :=
  ⟨q, MarkedIdealTransform.fil_101 hm⟩

theorem transform_condition_mono {k : Type u} [Field k] {W : Scheme.{u}}
    {I : W.IdealSheafData} {m : ℕ} {Mem h_arg_2179 : Set ↥W} {Z : W.IdealSheafData}
    (h : admissible_center_on_locus k W I m Mem Z) (hsub : Mem ⊆ h_arg_2179) : admissible_center_on_locus k W I m h_arg_2179 Z := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, marked_transform_mono_1 hsub hq⟩

theorem MarkedReductionCertificate.stage_transform_condition {P : ℕ → Prop} {A B : scheme_parameter_type.{u}}
    (hs : MarkedReductionCertificate P A B) (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (t : ℕ) (ht : t < (A T).toBlowupSequence_1.length) :
    admissible_center_on_locus T.base ((A T).toBlowupSequence_1.extend_by_product t) ((A T).ideal t) T.mult
      ((A T).product_extension_locus t) ((A T).toBlowupSequence_1.center t) :=
  ⟨(A T).boundary_structure_morphism t, hs.cert T hV hP t ht⟩

end SchemeGeometry_7
