import Mathlib
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.FlatBaseChangeCompatible_M04576
import R.PlaneInterpolationBound_M40628
import R.OrderLocusSubsetSupport_M99909
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M85715
import R.SchemeWithIdealCongr_M47791
import R.IdealMorphismTransport_M92362
import R.SurjectiveOfFiniteLocalIdeals_M69294
import R.IdealSpecializationAxioms_M37858
import R.GapBasisMembership_M80040
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightTransfer_M97270
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.EmptyOrderLocusComap_M47902
import R.CubicSplittingHeightTransfer_M15555
import R.GapIdealCenterAdmissibility_M35643
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.IdealTowerBaseChange_M22408
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry_7

namespace SchemeBlowups

def induced_base_hom (T : SchemeOverField.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (SchemeGeometry_1.cubic_splitting_height_transfer T).base →+* L := f

def lift_to_scheme_transform (A : SchemeOverField.{u}) (wed_100 : A.theta_value_entry_nonvanishing) (L : Type u) [Field L]
    (f : A.base →+* L) : (SchemeAlgebra.scheme_transform A wed_100).base →+* L := f

theorem normalized_structure_morphism_1 (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec = SchemeAlgebra.normalized_scheme_projection T wed_100 ≫ T.structure_morphism_to_spec :=
  SchemeAlgebra.normalized_structure_morphism T wed_100

theorem field_extension_projection_surjective (T : SchemeOverField.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) :
    AlgebraicGeometry.Surjective (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
    (CategoryTheory.IsPullback.of_hasPullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)).flip
    (SchemeGeometry_7.spec_field_map_surjective T.base L f)

theorem order_field_base_change (T : SchemeOverField.{u}) (L : Type u) [Field L]
    (f : T.base →+* L)
    (h_loc_11950 : ∀ y : ↥(T.stable_under_base_changed_endomorphism L f).scheme,
      ideal_order_at (T.stable_under_base_changed_endomorphism L f).ideal y
        = ideal_order_at T.ideal ((pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) y))
    (hemp : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    order_at_least_locus (T.stable_under_base_changed_endomorphism L f).ideal T.mult = (∅ : Set ↥(T.stable_under_base_changed_endomorphism L f).scheme) := by
  apply Set.subset_empty_iff.mp
  intro y hy
  have h1 := (mem_order_at_least_locus (T.stable_under_base_changed_endomorphism L f).ideal T.mult y).1 hy
  rw [h_loc_11950 y] at h1
  have h2 : (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) y ∈ order_at_least_locus T.ideal T.mult :=
    (mem_order_at_least_locus T.ideal T.mult _).2 h1
  rw [hemp] at h2
  simp at h2

def scheme_tower_condition : Prop :=
  ∀ (T : SchemeOverField.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.theta_value_entry_nonvanishing → (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing

def scheme_boundary_condition : Prop :=
  ∀ (T : SchemeOverField.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.theta_value_entry_nonvanishing → ∀ y : ↥(T.stable_under_base_changed_endomorphism L f).scheme,
      ideal_order_at (T.stable_under_base_changed_endomorphism L f).ideal y
        = ideal_order_at T.ideal ((pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) y)

def scheme_base_change_condition : Prop :=
  ∀ (S : SchemeOverField.{u}) (L : Type u) [Field L] [CharZero L] (f : S.base →+* L),
    S.theta_value_entry_nonvanishing → (S.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing →
    ∀ H : S.scheme.IdealSheafData,
      (∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
        ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H) →
      ideal_sheaves_over_field S.structure_morphism_to_spec [H] →
      ((∀ [AlgebraicGeometry.LocallyOfFiniteType (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec],
          ideal_sheaf_order_condition_1 (S.stable_under_base_changed_endomorphism L f).base (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec
            (S.stable_under_base_changed_endomorphism L f).ideal (S.stable_under_base_changed_endomorphism L f).mult
            (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)))) ∧
        ideal_sheaves_over_field (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec
          [H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))])

private theorem comp_assoc_of_factorization {X Y Z W V : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ W) (b : Y ⟶ Z) (c : Z ⟶ W) (r : X ⟶ V) (s : V ⟶ W)
    (hq : q = b ≫ c) (h : p ≫ q = r ≫ s) :
    (p ≫ b) ≫ c = r ≫ s := by
  rw [Category.assoc, ← hq]
  exact h

theorem normalized_projection_comp (A : SchemeOverField.{u}) (wed_100 : A.theta_value_entry_nonvanishing) (L : Type u) [Field L]
    (f : A.base →+* L) :
    (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))
        ≫ SchemeAlgebra.normalized_scheme_projection A wed_100) ≫ A.structure_morphism_to_spec
      = pullback.snd (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))
        ≫ spec_map_of_field_hom A.base L f :=
  comp_assoc_of_factorization
    (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
      (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f)))
    (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
    (SchemeAlgebra.normalized_scheme_projection A wed_100)
    A.structure_morphism_to_spec
    (pullback.snd (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
      (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f)))
    (spec_map_of_field_hom A.base L f)
    (normalized_structure_morphism_1 A wed_100)
    pullback.condition

def transform_fiber_morphism (A : SchemeOverField.{u}) (wed_100 : A.theta_value_entry_nonvanishing) (L : Type u) [Field L]
    (f : A.base →+* L) :
    ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).scheme ⟶
      (A.stable_under_base_changed_endomorphism L f).scheme :=
  pullback.lift
    (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
        (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))
      ≫ SchemeAlgebra.normalized_scheme_projection A wed_100)
    (pullback.snd (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
      (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f)))
    (normalized_projection_comp A wed_100 L f)

abbrev normalized_base_change (A : SchemeOverField.{u}) (wed_100 : A.theta_value_entry_nonvanishing) (L : Type u) [Field L]
    (f : A.base →+* L) (hv' : (A.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) : Scheme.{u} :=
  pullback (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)

private theorem decide_true_iff (p : Prop) (i : Decidable p) :
    (@decide p i = true) ↔ p := by
  cases i with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hb => Bool.noConfusion hb, fun hp => absurd hp h⟩

private theorem not_decide_eq_true (p : Prop) (i : Decidable p) :
    ((!(@decide p i)) = true) ↔ ¬ p := by
  cases i with
  | isTrue h => exact ⟨fun hb => Bool.noConfusion hb, fun hn => absurd h hn⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem transform_ideal_sheaves_eq_filter {X : Scheme.{u}}
    {q : X.IdealSheafData → Bool} (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (E : List X.IdealSheafData) :
    SchemeOverField.transform_ideal_sheaves E = List.filter q E := by
  unfold SchemeOverField.transform_ideal_sheaves
  refine congrArg (fun r => List.filter r E) (funext fun D => ?_)
  refine Bool.eq_iff_iff.mpr ?_
  rw [hq D]
  exact not_decide_eq_true _ _

private theorem filter_map_comap {X Y : Scheme.{u}} (g : X ⟶ Y)
    (p : Y.IdealSheafData → Bool) (q : X.IdealSheafData → Bool)
    (hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D) (E : List Y.IdealSheafData) :
    List.filter q (List.map (fun D => D.comap g) E)
      = List.map (fun D => D.comap g) (List.filter p E) := by
  induction E with
  | nil => simp
  | cons D E ih =>
      cases hD : p D
      · simp [hpq D, hD, ih]
      · simp [hpq D, hD, ih]

private theorem filter_comap_eq {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.Surjective g]
    {p : Y.IdealSheafData → Bool} {q : X.IdealSheafData → Bool}
    {E : List Y.IdealSheafData} {E' : List X.IdealSheafData}
    (hp : ∀ D : Y.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (h_loc_108 : SchemeOverField.transform_ideal_sheaves (List.map (fun D => D.comap g) E)
      = SchemeOverField.transform_ideal_sheaves E') :
    List.filter q E' = List.map (fun D => D.comap g) (List.filter p E) := by
  have hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D := by
    intro D
    refine Bool.eq_iff_iff.mpr ?_
    rw [hq, hp]
    exact comap_ne_top_iff_of_surjective g D
  have h1 : List.filter q (List.map (fun D => D.comap g) E) = List.filter q E' := by
    rw [← transform_ideal_sheaves_eq_filter hq (List.map (fun D => D.comap g) E),
      ← transform_ideal_sheaves_eq_filter hq E']
    exact h_loc_108
  rw [← h1]
  exact filter_map_comap g p q hpq E

theorem normalize_boundary_base_change (T : SchemeOverField.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E') :
    SchemeGeometry_1.cubic_splitting_height_transfer ((T.stable_under_base_changed_endomorphism L f).with_boundary E')
      = (SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism L (induced_base_hom T L f) := by
  have hsurj : AlgebraicGeometry.Surjective
      (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) :=
    field_extension_projection_surjective T L f
  have hb : (SchemeGeometry_1.cubic_splitting_height_transfer ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).boundary
      = List.map (fun D => D.comap (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
          (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary := by
    rw [SchemeGeometry_1.reduced_boundary_eq_filter, SchemeGeometry_1.reduced_boundary_eq_filter,
      SchemeOverField.with_boundary_boundary]
    refine filter_comap_eq
      (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) ?_ ?_ ?_
    · intro _
      exact decide_true_iff _ _
    · intro _
      exact decide_true_iff _ _
    · have h := (SchemeOverField.boundary_relation_iff_transform_eq ((T.stable_under_base_changed_endomorphism L f).boundary) E').mp hE
      rw [SchemeOverField.base_change_boundary] at h
      exact h
  exact congrArg (fun E : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData =>
    (T.stable_under_base_changed_endomorphism L f).with_boundary E) hb

private theorem comap_three {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (I : X.IdealSheafData) : ((I.comap p).comap c).comap q = I.comap (q ≫ c ≫ p) := by
  simp [Scheme.IdealSheafData.comap_comp]

private theorem map_comap_comp {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (E : List X.IdealSheafData) :
    List.map (fun D => D.comap q)
        (List.map (fun D => D.comap c) (List.map (fun D => D.comap p) E))
      = List.map (fun D => D.comap (q ≫ c ≫ p)) E := by
  induction E with
  | nil => rfl
  | cons D adjoin_complex_parameters ih => simp only [List.map_cons, comap_three, ih]

private theorem iterated_comap_eq {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (I : X.IdealSheafData) (I₁ : S₁.IdealSheafData) (I₂ : S₂.IdealSheafData)
    (h₁ : I₁ = (I.comap p₁).comap c₁) (h₂ : I₂ = (I.comap p₂).comap c₂)
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    I₁.comap q₁ = I₂.comap q₂ := by
  subst h₁
  subst h₂
  rw [comap_three, comap_three, hk]

private theorem iterated_boundary_comap_eq {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (E : List X.IdealSheafData) (E₁ : List S₁.IdealSheafData) (E₂ : List S₂.IdealSheafData)
    (h₁ : E₁ = List.map (fun D => D.comap c₁) (List.map (fun D => D.comap p₁) E))
    (h₂ : E₂ = List.map (fun D => D.comap c₂) (List.map (fun D => D.comap p₂) E))
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    List.map (fun D => D.comap q₁) E₁ = List.map (fun D => D.comap q₂) E₂ := by
  subst h₁
  subst h₂
  rw [map_comap_comp, map_comap_comp, hk]

private theorem comp_structure_eq_of_square {Q S₁ S₂ Y W : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y) (c₂ : S₂ ⟶ Y) (sY : Y ⟶ W)
    (s₁ : S₁ ⟶ W) (s₂ : S₂ ⟶ W)
    (h₁ : s₁ = c₁ ≫ sY) (h₂ : c₂ ≫ sY = s₂) (hpc : q₁ ≫ c₁ = q₂ ≫ c₂) :
    q₁ ≫ s₁ = q₂ ≫ s₂ := by
  subst h₁
  subst h₂
  rw [← Category.assoc, hpc, Category.assoc]

private theorem triple_comp_eq_of_square {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (cc : S₂ ⟶ Y₁)
    (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (hpc : q₁ ≫ c₁ = q₂ ≫ cc) (hcf : cc ≫ p₁ = c₂ ≫ p₂) :
    q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂ := by
  rw [← Category.assoc, hpc, Category.assoc, hcf]

private theorem scheme_with_ideal_mk_congr_2 (k : Type u) [Field k] (Y : Scheme.{u})
    (q q' : Y ⟶ Spec (CommRingCat.of k)) (I I' : Y.IdealSheafData) (m : ℕ)
    (E E' : List Y.IdealSheafData) (hq : q = q') (hI : I = I') (hE : E = E') :
    SchemeOverField.mk k Y q I m E = SchemeOverField.mk k Y q' I' m E' := by
  subst hq
  subst hI
  subst hE
  rfl

theorem pullback_scheme_data_eq (hderiv : scheme_with_ideal_resolution_condition.{u})
    (A : SchemeOverField.{u}) (wed_100 : A.theta_value_entry_nonvanishing) (L : Type u) [Field L] [CharZero L]
    (f : A.base →+* L) (hv' : (A.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing) :
    (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').pullback_scheme_data
        (normalized_base_change A wed_100 L f hv')
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)
          ≫ (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').structure_morphism_to_spec)
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f))
      = ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).pullback_scheme_data
        (normalized_base_change A wed_100 L f hv')
        (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)
          ≫ ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L
              (lift_to_scheme_transform A wed_100 L f)).structure_morphism_to_spec)
        (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f)) := by
  have hcf : transform_fiber_morphism A wed_100 L f ≫ pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)
      = pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))
        ≫ SchemeAlgebra.normalized_scheme_projection A wed_100 := by
    unfold transform_fiber_morphism
    exact pullback.lift_fst _ _ _
  have hcs : transform_fiber_morphism A wed_100 L f ≫ (A.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec
      = ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).structure_morphism_to_spec := by
    simp only [SchemeOverField.base_change_structure_morphism]
    unfold transform_fiber_morphism
    exact pullback.lift_snd _ _ _
  have hT : SchemeAlgebra.gap_basis_ideal (A.stable_under_base_changed_endomorphism L f) hv'
      = (SchemeAlgebra.gap_basis_ideal A wed_100).comap
        (pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)) := by
    have : CharZero A.base := wed_100.charZero
    have : AlgebraicGeometry.Smooth A.structure_morphism_to_spec := wed_100.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType A.structure_morphism_to_spec := wed_100.membership_eq
    have : AlgebraicGeometry.Smooth (pullback.snd A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)) :=
      hv'.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)) := hv'.membership_eq
    exact smooth_field_change hderiv A.base L f A.structure_morphism_to_spec
      (pullback.snd A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f))
      (pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f))
      (IsPullback.of_hasPullback A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)) A.ideal A.mult
  have hlo_102 :
      pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)
          ≫ SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv'
            ≫ pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)
        = pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)
          ≫ pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
              (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))
            ≫ SchemeAlgebra.normalized_scheme_projection A wed_100 :=
    triple_comp_eq_of_square _ _ _ _ (transform_fiber_morphism A wed_100 L f) _ _ pullback.condition hcf
  have hI1 : (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').ideal
      = ((SchemeAlgebra.gap_basis_ideal A wed_100).comap
          (pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f))).comap
        (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') := by
    rw [SchemeAlgebra.normalized_projection_ideal, hT]
    exact rfl
  have hI2 : ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).ideal
      = ((SchemeAlgebra.gap_basis_ideal A wed_100).comap (SchemeAlgebra.normalized_scheme_projection A wed_100)).comap
        (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))) := by
    rw [SchemeOverField.base_change_ideal_eq_comap, SchemeAlgebra.normalized_projection_ideal]
    exact rfl
  have number_field_polynomial_4 : (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').boundary
      = List.map (fun D => D.comap (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv'))
        (List.map (fun D => D.comap (pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)))
          A.boundary) := by
    rw [SchemeAlgebra.normalized_projection_boundary, SchemeOverField.base_change_boundary]
    exact rfl
  have double_block_equiv_1 : ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).boundary
      = List.map (fun D => D.comap
            (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
              (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))))
        (List.map (fun D => D.comap (SchemeAlgebra.normalized_scheme_projection A wed_100)) A.boundary) := by
    rw [SchemeOverField.base_change_boundary, SchemeAlgebra.normalized_projection_boundary]
    exact rfl
  have eval2_smul_of_is_homogeneous :
      pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)
          ≫ (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').structure_morphism_to_spec
        = pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)
          ≫ ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L
              (lift_to_scheme_transform A wed_100 L f)).structure_morphism_to_spec :=
    comp_structure_eq_of_square _ _ _ _ _ _ _
      (SchemeAlgebra.normalized_structure_morphism (A.stable_under_base_changed_endomorphism L f) hv') hcs pullback.condition
  have sum_auxiliary_coordinates_bound :
      (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').ideal.comap
          (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f))
        = ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).ideal.comap
          (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)) :=
    iterated_comap_eq _ _ _ _ _ _ _ _ _ hI1 hI2 hlo_102
  have noe_100 :
      List.map
          (fun D => D.comap (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))
          (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').boundary
        = List.map
          (fun D => D.comap (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))
          ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).boundary :=
    iterated_boundary_comap_eq _ _ _ _ _ _ _ _ _ number_field_polynomial_4 double_block_equiv_1 hlo_102
  exact scheme_with_ideal_mk_congr_2 L (normalized_base_change A wed_100 L f hv') _ _ _ _
    (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').mult _ _ eval2_smul_of_is_homogeneous sum_auxiliary_coordinates_bound noe_100

private theorem flat_fst_of_pullback {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Flat b) : AlgebraicGeometry.Flat fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip hb

private theorem surjective_pullback_first {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Surjective b) : AlgebraicGeometry.Surjective fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq.flip hb

private theorem smooth_pullback_first {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Smooth b) : AlgebraicGeometry.Smooth fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip hb

private theorem is_pullback_congr_1 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd snd_padic_complex_valuation : W ⟶ Y}
    {a a' : X ⟶ Z} {b : Y ⟶ Z} (h : CategoryTheory.IsPullback fst snd a b)
    (hs : snd_padic_complex_valuation = snd) (ha : a = a') : CategoryTheory.IsPullback fst snd_padic_complex_valuation a' b := by
  subst hs
  subst ha
  exact h

private theorem scheme_transform_field_extension (A : SchemeOverField.{u}) (wed_100 : A.theta_value_entry_nonvanishing)
    (L : Type u) [Field L] (f : A.base →+* L) :
    CategoryTheory.IsPullback
      (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
        (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f)))
      (transform_fiber_morphism A wed_100 L f)
      (SchemeAlgebra.normalized_scheme_projection A wed_100)
      (pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)) := by
  have hfst : transform_fiber_morphism A wed_100 L f ≫ pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)
      = pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))
        ≫ SchemeAlgebra.normalized_scheme_projection A wed_100 := pullback.lift_fst _ _ _
  have hsnd : transform_fiber_morphism A wed_100 L f ≫ pullback.snd A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)
      = pullback.snd (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f)) :=
    pullback.lift_snd _ _ _
  refine CategoryTheory.IsPullback.of_bot ?_ hfst.symm
    (CategoryTheory.IsPullback.of_hasPullback A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f))
  exact is_pullback_congr_1
    (CategoryTheory.IsPullback.of_hasPullback (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
      (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f)))
    hsnd (normalized_structure_morphism_1 A wed_100)

private theorem normalized_gap_basis_singleton (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (H : S.scheme.IdealSheafData) (h_loc_23664 : ideal_sheaves_over_field S.structure_morphism_to_spec [H]) :
    (S.with_boundary [H]).theta_value_entry_nonvanishing :=
  ⟨hV.charZero, hV.membership_eq, hV.sheaf_membership_identity, hV.one_le_mult,
    hV.quasi_compact, hV.smooth, h_loc_23664⟩

private theorem comparison_square_commutes
    {Sym_100 fin_108 h_arg_12555 h_arg_8720 h_arg_6415 h_arg_5334 : Scheme.{u}}
    (hh : fin_108 ⟶ Sym_100) (g : h_arg_12555 ⟶ Sym_100) (g' : h_arg_8720 ⟶ fin_108) (p : h_arg_6415 ⟶ fin_108) (is_term_of_coordinate_selection : h_arg_6415 ⟶ h_arg_12555)
    (q₁ : h_arg_5334 ⟶ h_arg_8720) (q₂ : h_arg_5334 ⟶ h_arg_6415)
    (hfh : AlgebraicGeometry.Flat hh) (hfq : AlgebraicGeometry.Flat q₁)
    (hfg' : AlgebraicGeometry.Flat g')
    (hsq : AlgebraicGeometry.Surjective q₁) (h_surj_4 : AlgebraicGeometry.Surjective g')
    (h_le_7972 : q₁ ≫ g' = q₂ ≫ p) (h_le_7863 : p ≫ hh = is_term_of_coordinate_selection ≫ g)
    (u : BlowupSequence_1 h_arg_5334) (bilinear_mem_shifted_stage : BlowupSequence_1 h_arg_8720) (h_arg_14516 : BlowupSequence_1 h_arg_6415) (coordinate_row_pairing : BlowupSequence_1 h_arg_12555)
    (dA : BlowupSequence_1 Sym_100) (h_le_1636 : BlowupSequence_1 fin_108)
    (hX : scheme_data_compatible q₁ u bilinear_mem_shifted_stage) (hY : scheme_data_compatible q₂ u h_arg_14516)
    (int_109 : scheme_data_compatible is_term_of_coordinate_selection h_arg_14516 coordinate_row_pairing)
    (h_le_1245 : scheme_data_compatible g coordinate_row_pairing dA) (h_loc_15222 : scheme_data_compatible g' bilinear_mem_shifted_stage h_le_1636) :
    scheme_data_compatible hh h_le_1636 dA := by
  have := hfh
  have := hfq
  have := hfg'
  have := hsq
  have := h_surj_4
  have hfc : AlgebraicGeometry.Flat (q₁ ≫ g') := inferInstance
  have aev_102 : AlgebraicGeometry.Surjective (q₁ ≫ g') := inferInstance
  have FreeGradedGenerators : scheme_data_compatible (q₁ ≫ g') u h_le_1636 := hX.comp h_loc_15222
  have M2 : scheme_data_compatible (q₂ ≫ (is_term_of_coordinate_selection ≫ g)) u dA := hY.comp (int_109.comp h_le_1245)
  have hcomp : (q₁ ≫ g') ≫ hh = q₂ ≫ (is_term_of_coordinate_selection ≫ g) := by
    rw [h_le_7972, Category.assoc, h_le_7863]
  have h_loc_10669 : scheme_data_compatible ((q₁ ≫ g') ≫ hh) u dA := M2.scheme_data_map_congr hcomp.symm
  have lie_word_functional_list : scheme_data_compatible (q₁ ≫ g') u (dA.flat_pullback hh) := h_loc_10669.compatible_flat_pullback
  have heqv : h_le_1636.isomorphic_blowup_sequences (dA.flat_pullback hh) := FreeGradedGenerators.ten_variable_degree_induction lie_word_functional_list (BlowupSequence_1.blowup_sequence_compatible_refl u)
  exact (flat_base_change_compatible dA hh).scheme_data_compatible_of_equivalent heqv.symm

private theorem boundary_base_change_of_spec
    (hderiv : scheme_with_ideal_resolution_condition.{u}) (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (Inv_100 : ℕ → scheme_parameter_type.{u}) (subgroup_coefficient_ring : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (Inv_100 j) subgroup_coefficient_ring)
    (h_arg_4241 : induction_condition.{u} P)
    (h_arg_9226 : scheme_tower_condition.{u}) (h_arg_4308 : scheme_boundary_condition.{u}) (h_arg_6441 : scheme_base_change_condition.{u})
    (A : SchemeOverField.{u}) (wed_100 : A.theta_value_entry_nonvanishing) (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    (exists_chain_preimage : AlgebraicGeometry.Flat (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
      (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))))
    (h_loc_1195 : SchemeConstructions_1.CubicSplittingHeightData P A) (h_arg_3192 : SchemeConstructions_1.CubicSplittingHeightData P (A.stable_under_base_changed_endomorphism L f))
    (h_loc_11135 : ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).dim
      ≤ (A.stable_under_base_changed_endomorphism L f).dim) :
    scheme_data_compatible
      (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
        (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f)))
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv (A.stable_under_base_changed_endomorphism L f) (fun S' _ i => Inv_100 i S')
        ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f))
        ((SchemeAlgebra.normalized_gap_ideal A wed_100).comap
          (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
            (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L
              (lift_to_scheme_transform A wed_100 L f))))).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeAlgebra.transformed_ideal_tower A wed_100 hinv (SchemeConstructions_1.specialization_by_dimension Inv_100 A)).blowup_sequence_of_tower_with_centers := by
  have := exists_chain_preimage
  have h_subset_27 : (SchemeAlgebra.scheme_transform A wed_100).theta_value_entry_nonvanishing :=
    BlowupSequence_2.gap_ideal_center_admissibility h_loc_6437 P A h_loc_1195
  have h_loc_9785 : ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).theta_value_entry_nonvanishing :=
    h_arg_9226 (SchemeAlgebra.scheme_transform A wed_100) L (lift_to_scheme_transform A wed_100 L f) h_subset_27
  have hadm := h_arg_6441 (SchemeAlgebra.scheme_transform A wed_100) L (lift_to_scheme_transform A wed_100 L f) h_subset_27 h_loc_9785
    (SchemeAlgebra.normalized_gap_ideal A wed_100)
    (BlowupSequence_2.gap_basis_membership h_loc_6437 P A h_loc_1195)
    (BlowupSequence_2.normalized_affine_cover_reduction h_loc_6437 P A h_loc_1195)
  have h_loc_12522 : ∀ x : ↥((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).scheme,
      ideal_order_at ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).ideal x
        ≤ ((((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L
            (lift_to_scheme_transform A wed_100 L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_arg_4308 (SchemeAlgebra.scheme_transform A wed_100) L (lift_to_scheme_transform A wed_100 L f) h_subset_27 x]
    exact BlowupSequence_2.transform_order_le_mult h_loc_6437 P A h_loc_1195 _
  exact SchemeFiber.boundary_base_change_resolution hderiv h_loc_6437 hinv P hmono Inv_100 subgroup_coefficient_ring hspec
    A (A.stable_under_base_changed_endomorphism L f) h_loc_1195.dimension_condition h_arg_3192.dimension_condition
    (SchemeAlgebra.scheme_transform A wed_100) h_subset_27
    (BlowupSequence_2.transform_order_le_mult h_loc_6437 P A h_loc_1195)
    (SchemeGeometry_4.transform_dim_le A wed_100) L (lift_to_scheme_transform A wed_100 L f) h_loc_9785 h_loc_12522 h_loc_11135
    (SchemeAlgebra.normalized_gap_ideal A wed_100)
    (BlowupSequence_2.gap_basis_membership h_loc_6437 P A h_loc_1195)
    (BlowupSequence_2.normalized_affine_cover_reduction h_loc_6437 P A h_loc_1195)
    hadm.1 hadm.2 h_arg_4241

theorem field_extension_compatibility_1
    (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (h_le_66 : SchemeModification.tower_scheme_resolution_condition.{u}) (h_loc_5708 : SchemeModification.boundary_resolution_condition_1.{u})
    (hderiv : scheme_with_ideal_resolution_condition.{u})
    (h_arg_9226 : scheme_tower_condition.{u}) (h_arg_4308 : scheme_boundary_condition.{u}) (h_arg_6441 : scheme_base_change_condition.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (Inv_100 : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (Inv_100 j) B)
    (h_arg_4241 : induction_condition.{u} P)
    (h_arg_11386 : SchemeConstructions_1.dimension_bound_condition.{u} P)
    (A : SchemeOverField.{u}) (wed_100 : A.theta_value_entry_nonvanishing)
    (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f))]
    (hv' : (A.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing)
    (h_loc_1195 : SchemeConstructions_1.CubicSplittingHeightData P A)
    (h_arg_3192 : SchemeConstructions_1.CubicSplittingHeightData P (A.stable_under_base_changed_endomorphism L f))
    (h_loc_11135 :
      ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).dim
        ≤ (A.stable_under_base_changed_endomorphism L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)
        ≫ ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).structure_morphism_to_spec))
    (h_loc_15167 : scheme_complexity (normalized_base_change A wed_100 L f hv') ≤ (A.stable_under_base_changed_endomorphism L f).dim)
    (d : SchemeTowerOver A.scheme) (d' : SchemeTowerOver (A.stable_under_base_changed_endomorphism L f).scheme)
    (hd : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection A wed_100)
      (SchemeAlgebra.transformed_ideal_tower A wed_100 hinv (SchemeConstructions_1.specialization_by_dimension Inv_100 A)).blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers)
    (hd' : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
      (SchemeAlgebra.transformed_ideal_tower (A.stable_under_base_changed_endomorphism L f) hv' hinv
        (SchemeConstructions_1.specialization_by_dimension Inv_100 (A.stable_under_base_changed_endomorphism L f))).blowup_sequence_of_tower_with_centers d'.blowup_sequence_of_tower_with_centers) :
    scheme_data_compatible (pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)) d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers := by
  have hfA : AlgebraicGeometry.Flat (pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f)) :=
    inferInstance
  have h_loc_24043 : (SchemeAlgebra.scheme_transform A wed_100).theta_value_entry_nonvanishing :=
    BlowupSequence_2.gap_ideal_center_admissibility h_loc_6437 P A h_loc_1195
  have h_loc_469 : (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').theta_value_entry_nonvanishing :=
    BlowupSequence_2.gap_ideal_center_admissibility h_loc_6437 P (A.stable_under_base_changed_endomorphism L f) h_arg_3192
  have h_loc_20157 : ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).theta_value_entry_nonvanishing :=
    h_arg_9226 (SchemeAlgebra.scheme_transform A wed_100) L (lift_to_scheme_transform A wed_100 L f) h_loc_24043
  have h_loc_15434 := scheme_transform_field_extension A wed_100 L f
  have hfg : AlgebraicGeometry.Flat (SchemeAlgebra.normalized_scheme_projection A wed_100) :=
    SchemeAlgebra.flat_normalized_projection_1 A wed_100
  have hsg : AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection A wed_100) := (h_arg_11386 A h_loc_1195).1
  have h_loc_4832 : AlgebraicGeometry.Smooth (SchemeAlgebra.normalized_scheme_projection A wed_100) :=
    SchemeAlgebra.normalized_projection_smooth A wed_100
  have hfg' : AlgebraicGeometry.Flat (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') :=
    SchemeAlgebra.flat_normalized_projection_1 (A.stable_under_base_changed_endomorphism L f) hv'
  have h_surj_4 : AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') :=
    (h_arg_11386 (A.stable_under_base_changed_endomorphism L f) h_arg_3192).1
  have h_loc_7928 : AlgebraicGeometry.Smooth (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') :=
    SchemeAlgebra.normalized_projection_smooth (A.stable_under_base_changed_endomorphism L f) hv'
  have h_loc_13228 : AlgebraicGeometry.Flat (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
      (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))) :=
    flat_fst_of_pullback h_loc_15434 hfA
  have hfp : AlgebraicGeometry.Flat (transform_fiber_morphism A wed_100 L f) :=
    flat_fst_of_pullback h_loc_15434.flip hfg
  have commuting_matrix_polynomial_relation : AlgebraicGeometry.Surjective (transform_fiber_morphism A wed_100 L f) :=
    surjective_pullback_first h_loc_15434.flip hsg
  have h_loc_14775 : AlgebraicGeometry.Smooth (transform_fiber_morphism A wed_100 L f) :=
    smooth_pullback_first h_loc_15434.flip h_loc_4832
  have h_loc_15676 : CategoryTheory.IsPullback
      (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
      (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
      (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f) :=
    CategoryTheory.IsPullback.of_hasPullback _ _
  have h_loc_3379 := flat_fst_of_pullback h_loc_15676 hfp
  have h_loc_23134 := surjective_pullback_first h_loc_15676 commuting_matrix_polynomial_relation
  have h_loc_20402 := smooth_pullback_first h_loc_15676 h_loc_14775
  have h_loc_4930 := flat_fst_of_pullback h_loc_15676.flip hfg'
  have h_loc_19130 := surjective_pullback_first h_loc_15676.flip h_surj_4
  have h_le_6341 := smooth_pullback_first h_loc_15676.flip h_loc_7928
  have hT : SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
      = SchemeConstructions.pullback_scheme_with_ideal_along ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f))
        (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f)) :=
    pullback_scheme_data_eq hderiv A wed_100 L f hv'
  have h_loc_14925 : (SchemeConstructions.pullback_scheme_with_ideal_along
      ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f))
      (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
        (transform_fiber_morphism A wed_100 L f))).theta_value_entry_nonvanishing :=
    @SchemeMorphisms.IdealSpecializationAxioms.scheme_condition_of_normalized_gap combine_arithmetic_bounds
      ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)) h_loc_20157
      (normalized_base_change A wed_100 L f hv')
      (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)
        ≫ ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).structure_morphism_to_spec)
      (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
      h_le_6341 hqc rfl
  have h_loc_23551 : (SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
      (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
        (transform_fiber_morphism A wed_100 L f))).theta_value_entry_nonvanishing := by
    rw [hT]
    exact h_loc_14925
  have h_le_2148 : ((SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').with_boundary
      [SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv']).theta_value_entry_nonvanishing :=
    normalized_gap_basis_singleton (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
      h_loc_469 (SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv')
      (BlowupSequence_2.normalized_affine_cover_reduction h_loc_6437 P (A.stable_under_base_changed_endomorphism L f) h_arg_3192)
  have h_loc_14886 := @SchemeMorphisms.IdealSpecializationAxioms.scheme_condition_of_normalized_gap combine_arithmetic_bounds
    ((SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').with_boundary
      [SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv']) h_le_2148
    (normalized_base_change A wed_100 L f hv')
    (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)
      ≫ (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').structure_morphism_to_spec)
    (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
    h_loc_20402 h_loc_23551.quasi_compact rfl
  have h_loc_7698 : ideal_sheaves_over_field
      (SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f))).structure_morphism_to_spec
      [(SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f))] := h_loc_14886.scheme_compatibility
  have h_finite_15 : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f))).structure_morphism_to_spec := h_loc_23551.membership_eq
  have h_loc_10051 : ideal_sheaf_order_condition_1
      (SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f))).base
      (SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f))).structure_morphism_to_spec
      (SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f))).ideal
      (SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f))).mult
      ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
          (transform_fiber_morphism A wed_100 L f))) :=
    @h_loc_5708 (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').base inferInstance h_loc_469.charZero
      (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').scheme
      (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').structure_morphism_to_spec h_loc_469.smooth
      h_loc_469.membership_eq (normalized_base_change A wed_100 L f hv')
      (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
      h_loc_20402 h_loc_23551.membership_eq
      (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').ideal
      (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv').mult h_loc_469.one_le_mult
      (SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv')
      (BlowupSequence_2.gap_basis_membership h_loc_6437 P (A.stable_under_base_changed_endomorphism L f) h_arg_3192)
  have h_loc_16028 := SchemeConstructions_1.compare_ideals_over_field hT.symm
    h_loc_14925.membership_eq h_loc_23551.membership_eq
    ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
      (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)))
    ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
      (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)))
    HEq.rfl h_loc_10051
  have h_loc_726 := SchemeConstructions_1.ideal_list_property_of_comparison hT.symm
    [(SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
      (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))]
    [(SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
      (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))]
    HEq.rfl h_loc_7698
  have h_loc_2182 : ∀ x : ↥((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).scheme,
      ideal_order_at ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)).ideal x
        ≤ ((((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L
            (lift_to_scheme_transform A wed_100 L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_arg_4308 (SchemeAlgebra.scheme_transform A wed_100) L (lift_to_scheme_transform A wed_100 L f) h_loc_24043 x]
    exact BlowupSequence_2.transform_order_le_mult h_loc_6437 P A h_loc_1195 _
  have h_loc_23094 := h_arg_6441 (SchemeAlgebra.scheme_transform A wed_100) L (lift_to_scheme_transform A wed_100 L f) h_loc_24043 h_loc_20157
    (SchemeAlgebra.normalized_gap_ideal A wed_100)
    (BlowupSequence_2.gap_basis_membership h_loc_6437 P A h_loc_1195)
    (BlowupSequence_2.normalized_affine_cover_reduction h_loc_6437 P A h_loc_1195)
  have hX : scheme_data_compatible
      (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv (A.stable_under_base_changed_endomorphism L f) (fun S' _ i => Inv_100 i S')
        (SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
          (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))
        ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
          (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeAlgebra.transformed_ideal_tower (A.stable_under_base_changed_endomorphism L f) hv' hinv
        (SchemeConstructions_1.specialization_by_dimension Inv_100 (A.stable_under_base_changed_endomorphism L f))).blowup_sequence_of_tower_with_centers :=
    @SchemeModification.specialization_of_downward_closed h_loc_6437 combine_arithmetic_bounds h_le_66 h_loc_5708 hinv P hmono Inv_100 B hspec
      (A.stable_under_base_changed_endomorphism L f) h_arg_3192.dimension_condition
      (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv') h_loc_469
      (BlowupSequence_2.transform_order_le_mult h_loc_6437 P (A.stable_under_base_changed_endomorphism L f) h_arg_3192)
      (SchemeGeometry_4.transform_dim_le (A.stable_under_base_changed_endomorphism L f) hv')
      (SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv')
      (BlowupSequence_2.gap_basis_membership h_loc_6437 P (A.stable_under_base_changed_endomorphism L f) h_arg_3192)
      (BlowupSequence_2.normalized_affine_cover_reduction h_loc_6437 P (A.stable_under_base_changed_endomorphism L f) h_arg_3192)
      (normalized_base_change A wed_100 L f hv')
      (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
      h_loc_20402 h_loc_3379 h_loc_23134 h_loc_23551 h_loc_15167
      ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)))
      h_loc_10051 h_loc_7698
  have h_mem_1528 : scheme_data_compatible
      (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv (A.stable_under_base_changed_endomorphism L f) (fun S' _ i => Inv_100 i S')
        (SchemeConstructions.pullback_scheme_with_ideal_along ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f))
          (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))
        ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
          (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv (A.stable_under_base_changed_endomorphism L f) (fun S' _ i => Inv_100 i S')
        ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f))
        ((SchemeAlgebra.normalized_gap_ideal A wed_100).comap
          (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
            (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L
              (lift_to_scheme_transform A wed_100 L f))))).boundary_tower_of_maximal.toBlowupSequence_1 :=
    @SchemeModification.specialization_of_downward_closed h_loc_6437 combine_arithmetic_bounds h_le_66 h_loc_5708 hinv P hmono Inv_100 B hspec
      (A.stable_under_base_changed_endomorphism L f) h_arg_3192.dimension_condition
      ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f)) h_loc_20157 h_loc_2182 h_loc_11135
      ((SchemeAlgebra.normalized_gap_ideal A wed_100).comap
        (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f))))
      h_loc_23094.1 h_loc_23094.2
      (normalized_base_change A wed_100 L f hv')
      (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
      h_le_6341 h_loc_4930 h_loc_19130 h_loc_14925 h_loc_15167
      ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)))
      h_loc_16028 h_loc_726
  have h_loc_5282 : (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv (A.stable_under_base_changed_endomorphism L f) (fun S' _ i => Inv_100 i S')
        (SchemeConstructions.pullback_scheme_with_ideal_along ((SchemeAlgebra.scheme_transform A wed_100).stable_under_base_changed_endomorphism L (lift_to_scheme_transform A wed_100 L f))
          (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))
        ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
          (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))).boundary_tower_of_maximal.toBlowupSequence_1
      = (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv (A.stable_under_base_changed_endomorphism L f) (fun S' _ i => Inv_100 i S')
        (SchemeConstructions.pullback_scheme_with_ideal_along (SchemeAlgebra.scheme_transform (A.stable_under_base_changed_endomorphism L f) hv')
          (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))
        ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
          (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
            (transform_fiber_morphism A wed_100 L f)))).boundary_tower_of_maximal.toBlowupSequence_1 :=
    eq_of_heq (SchemeConstructions_1.ideal_transport_heq hinv (A.stable_under_base_changed_endomorphism L f)
      (fun S' _ i => Inv_100 i S') hT.symm
      ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)))
      ((SchemeAlgebra.normalized_gap_ideal (A.stable_under_base_changed_endomorphism L f) hv').comap
        (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f)))
      HEq.rfl)
  have hY := h_mem_1528.scheme_data_compatible_congr_1 h_loc_5282
  have int_109 := boundary_base_change_of_spec hderiv h_loc_6437 hinv P hmono Inv_100 B hspec h_arg_4241
    h_arg_9226 h_arg_4308 h_arg_6441 A wed_100 L f h_loc_13228 h_loc_1195 h_arg_3192 h_loc_11135
  exact comparison_square_commutes (pullback.fst A.structure_morphism_to_spec (spec_map_of_field_hom A.base L f))
    (SchemeAlgebra.normalized_scheme_projection A wed_100) (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv')
    (transform_fiber_morphism A wed_100 L f)
    (pullback.fst (SchemeAlgebra.scheme_transform A wed_100).structure_morphism_to_spec
      (spec_map_of_field_hom (SchemeAlgebra.scheme_transform A wed_100).base L (lift_to_scheme_transform A wed_100 L f)))
    (pullback.fst (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
    (pullback.snd (SchemeAlgebra.normalized_scheme_projection (A.stable_under_base_changed_endomorphism L f) hv') (transform_fiber_morphism A wed_100 L f))
    hfA h_loc_3379 hfg' h_loc_23134 h_surj_4 pullback.condition h_loc_15434.w.symm
    _ _ _ _ _ _ hX hY int_109 hd hd'

private theorem comp_eq_of_heq
    (hinv : IdealSheafLocusInvariance.{u}) (Inv_100 : ℕ → scheme_parameter_type.{u})
    {T₁ T₂ : SchemeOverField.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.theta_value_entry_nonvanishing) (hv₂ : T₂.theta_value_entry_nonvanishing) (d : SchemeTowerOver T₁.scheme)
    {Z : Scheme.{u}} (ψ : T₁.scheme ⟶ Z) (ψ' : T₂.scheme ⟶ Z) (hψ : HEq ψ ψ')
    (w : BlowupSequence_1 Z)
    (automorphy_function_size : ∀ e : SchemeTowerOver T₂.scheme,
      scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T₂ hv₂)
          (SchemeAlgebra.transformed_ideal_tower T₂ hv₂ hinv
            (SchemeConstructions_1.specialization_by_dimension Inv_100 T₂)).blowup_sequence_of_tower_with_centers e.blowup_sequence_of_tower_with_centers →
        scheme_data_compatible ψ' e.blowup_sequence_of_tower_with_centers w)
    (hd : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T₁ hv₁)
      (SchemeAlgebra.transformed_ideal_tower T₁ hv₁ hinv
        (SchemeConstructions_1.specialization_by_dimension Inv_100 T₁)).blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) :
    scheme_data_compatible ψ d.blowup_sequence_of_tower_with_centers w := by
  subst hT
  have h_loc_2490 : ψ = ψ' := eq_of_heq hψ
  subst h_loc_2490
  exact automorphy_function_size d hd

theorem field_reduction_of_compatibility
    (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (h_le_66 : SchemeModification.tower_scheme_resolution_condition.{u}) (h_loc_5708 : SchemeModification.boundary_resolution_condition_1.{u})
    (hderiv : scheme_with_ideal_resolution_condition.{u})
    (h_arg_9226 : scheme_tower_condition.{u}) (h_arg_4308 : scheme_boundary_condition.{u}) (h_arg_6441 : scheme_base_change_condition.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (Inv_100 : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (Inv_100 j) B)
    (h_arg_4241 : induction_condition.{u} P)
    (finite_place_sum_of_projective_image : SchemeConstructions_1.ProperCenterCondition hinv P Inv_100)
    (h_le_3771 : SchemeConstructions_1.tower_parameter_condition hinv P Inv_100)
    (h_arg_11386 : SchemeConstructions_1.dimension_bound_condition.{u} P)
    (htv : SchemeConstructions_1.normalized_gap_basis_transfer.{u})
    (htm : SchemeConstructions_1.proper_center_hypothesis.{u})
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))]
    (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E')
    (hV' : ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing)
    (hP' : P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim)
    (h_loc_11135 :
      ((SchemeAlgebra.scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) (htv T hV)).stable_under_base_changed_endomorphism L
          (lift_to_scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) (htv T hV) L (induced_base_hom T L f))).dim
        ≤ (T.stable_under_base_changed_endomorphism L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (SchemeAlgebra.normalized_scheme_projection ((SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism L (induced_base_hom T L f))
            (h_arg_9226 (SchemeGeometry_1.cubic_splitting_height_transfer T) L (induced_base_hom T L f) (htv T hV)))
          (transform_fiber_morphism (SchemeGeometry_1.cubic_splitting_height_transfer T) (htv T hV) L (induced_base_hom T L f))
        ≫ ((SchemeAlgebra.scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) (htv T hV)).stable_under_base_changed_endomorphism L
            (lift_to_scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) (htv T hV) L (induced_base_hom T L f))).structure_morphism_to_spec))
    (h_loc_15167 : scheme_complexity
        (normalized_base_change (SchemeGeometry_1.cubic_splitting_height_transfer T) (htv T hV) L (induced_base_hom T L f)
          (h_arg_9226 (SchemeGeometry_1.cubic_splitting_height_transfer T) L (induced_base_hom T L f) (htv T hV)))
      ≤ (T.stable_under_base_changed_endomorphism L f).dim) :
    scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv Inv_100 ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv Inv_100 T).toBlowupSequence_1 := by
  have h_loc_11950 : ∀ y : ↥(T.stable_under_base_changed_endomorphism L f).scheme,
      ideal_order_at (T.stable_under_base_changed_endomorphism L f).ideal y
        = ideal_order_at T.ideal ((pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) y) :=
    h_arg_4308 T L f hV
  have h_loc_24133 : ∀ x : ↥((T.stable_under_base_changed_endomorphism L f).with_boundary E').scheme,
      ideal_order_at ((T.stable_under_base_changed_endomorphism L f).with_boundary E').ideal x
        ≤ ((((T.stable_under_base_changed_endomorphism L f).with_boundary E').mult : ℕ) : ℕ∞) := by
    intro x
    exact (h_loc_11950 x).le.trans (hO _)
  by_cases hemp : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have h1 : (SchemeConstructions_1.combine_ideal_sheaf_loci hinv Inv_100 T).length = 0 :=
      SchemeConstructions_1.combined_length_zero hinv P Inv_100 T hV hP hO hemp
    have h_loc_23356 : order_at_least_locus ((T.stable_under_base_changed_endomorphism L f).with_boundary E').ideal
        ((T.stable_under_base_changed_endomorphism L f).with_boundary E').mult = ∅ :=
      order_field_base_change T L f h_loc_11950 hemp
    have h2 : (SchemeConstructions_1.combine_ideal_sheaf_loci hinv Inv_100
        ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).length = 0 :=
      SchemeConstructions_1.combined_length_zero hinv P Inv_100
        ((T.stable_under_base_changed_endomorphism L f).with_boundary E') hV' hP' h_loc_24133 h_loc_23356
    exact scheme_data_compatible.compatible_of_length_zero_3
      (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv Inv_100 ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv Inv_100 T).toBlowupSequence_1 h2 h1
  · have h_loc_12599 : SchemeConstructions_1.CubicSplittingHeightData P T :=
      ⟨hP, hO, Set.nonempty_iff_ne_empty.mpr hemp, hV⟩
    have h_loc_25243 : SchemeConstructions_1.CubicSplittingHeightData P ((T.stable_under_base_changed_endomorphism L f).with_boundary E') := by
      have h_loc_20687 := field_extension_projection_surjective T L f
      refine ⟨hP', h_loc_24133, ?_, hV'⟩
      by_contra hcon
      exact hemp (empty_order_locus_of_comap
        (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) T.ideal T.mult
        (Set.not_nonempty_iff_eq_empty.mp hcon))
    obtain ⟨d, hd, h_loc_3471⟩ :=
      SchemeConstructions_1.exists_tower_of_reduction finite_place_sum_of_projective_image h_le_3771 htv htm T h_loc_12599
    obtain ⟨d', hd', h_arg_8399⟩ :=
      SchemeConstructions_1.exists_tower_of_reduction finite_place_sum_of_projective_image h_le_3771 htv htm
        ((T.stable_under_base_changed_endomorphism L f).with_boundary E') h_loc_25243
    rw [h_loc_3471, h_arg_8399]
    have hT : SchemeGeometry_1.cubic_splitting_height_transfer ((T.stable_under_base_changed_endomorphism L f).with_boundary E')
        = (SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism L (induced_base_hom T L f) :=
      normalize_boundary_base_change T L f E' hE
    have exists_chain_preimage : AlgebraicGeometry.Flat
        (pullback.fst (SchemeGeometry_1.cubic_splitting_height_transfer T).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeGeometry_1.cubic_splitting_height_transfer T).base L (induced_base_hom T L f))) :=
      inferInstanceAs
        (AlgebraicGeometry.Flat (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)))
    have h_loc_9770 : SchemeConstructions_1.CubicSplittingHeightData P
        ((SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism L (induced_base_hom T L f)) := by
      rw [← hT]
      exact h_loc_25243.cubic_splitting_height_transfer_1 htv
    refine comp_eq_of_heq hinv Inv_100 hT ((h_loc_25243.cubic_splitting_height_transfer_1 htv).valid)
      (h_arg_9226 (SchemeGeometry_1.cubic_splitting_height_transfer T) L (induced_base_hom T L f) (htv T hV)) d'
      (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) HEq.rfl d.blowup_sequence_of_tower_with_centers ?_ hd'
    intro e he
    exact field_extension_compatibility_1 h_loc_6437 combine_arithmetic_bounds h_le_66 h_loc_5708 hderiv h_arg_9226 h_arg_4308 h_arg_6441 hinv P
      hmono Inv_100 B hspec h_arg_4241 h_arg_11386 (SchemeGeometry_1.cubic_splitting_height_transfer T) (htv T hV) L (induced_base_hom T L f)
      (h_arg_9226 (SchemeGeometry_1.cubic_splitting_height_transfer T) L (induced_base_hom T L f) (htv T hV))
      (h_loc_12599.cubic_splitting_height_transfer_1 htv) h_loc_9770 h_loc_11135 hqc h_loc_15167 d e hd he

theorem resolution_of_specialization_axioms
    (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (h_le_66 : SchemeModification.tower_scheme_resolution_condition.{u}) (h_loc_5708 : SchemeModification.boundary_resolution_condition_1.{u})
    (hderiv : scheme_with_ideal_resolution_condition.{u})
    (h_arg_9226 : scheme_tower_condition.{u}) (h_arg_4308 : scheme_boundary_condition.{u}) (h_arg_6441 : scheme_base_change_condition.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (Inv_100 : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (Inv_100 j) B)
    (h_arg_4241 : induction_condition.{u} P)
    (finite_place_sum_of_projective_image : SchemeConstructions_1.ProperCenterCondition hinv P Inv_100)
    (transformed_vector_eigenvalue : SchemeConstructions_1.SchemeInductionRules hinv P Inv_100 B)
    (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))]
    (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E')
    (hV' : ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing)
    (hP' : P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim)
    (h_loc_11135 :
      ((SchemeAlgebra.scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T)
            (SchemeConstructions_1.resolution_of_scheme_induction transformed_vector_eigenvalue T hV)).stable_under_base_changed_endomorphism L
          (lift_to_scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T)
            (SchemeConstructions_1.resolution_of_scheme_induction transformed_vector_eigenvalue T hV) L (induced_base_hom T L f))).dim
        ≤ (T.stable_under_base_changed_endomorphism L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (SchemeAlgebra.normalized_scheme_projection ((SchemeGeometry_1.cubic_splitting_height_transfer T).stable_under_base_changed_endomorphism L (induced_base_hom T L f))
            (h_arg_9226 (SchemeGeometry_1.cubic_splitting_height_transfer T) L (induced_base_hom T L f)
              (SchemeConstructions_1.resolution_of_scheme_induction transformed_vector_eigenvalue T hV)))
          (transform_fiber_morphism (SchemeGeometry_1.cubic_splitting_height_transfer T)
            (SchemeConstructions_1.resolution_of_scheme_induction transformed_vector_eigenvalue T hV) L (induced_base_hom T L f))
        ≫ ((SchemeAlgebra.scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T)
              (SchemeConstructions_1.resolution_of_scheme_induction transformed_vector_eigenvalue T hV)).stable_under_base_changed_endomorphism L
            (lift_to_scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T)
              (SchemeConstructions_1.resolution_of_scheme_induction transformed_vector_eigenvalue T hV) L
              (induced_base_hom T L f))).structure_morphism_to_spec))
    (h_loc_15167 : scheme_complexity
        (normalized_base_change (SchemeGeometry_1.cubic_splitting_height_transfer T)
          (SchemeConstructions_1.resolution_of_scheme_induction transformed_vector_eigenvalue T hV) L (induced_base_hom T L f)
          (h_arg_9226 (SchemeGeometry_1.cubic_splitting_height_transfer T) L (induced_base_hom T L f)
            (SchemeConstructions_1.resolution_of_scheme_induction transformed_vector_eigenvalue T hV)))
      ≤ (T.stable_under_base_changed_endomorphism L f).dim) :
    scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv Inv_100 ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1
      (SchemeConstructions_1.combine_ideal_sheaf_loci hinv Inv_100 T).toBlowupSequence_1 := by
  exact field_reduction_of_compatibility h_loc_6437 combine_arithmetic_bounds h_le_66 h_loc_5708 hderiv h_arg_9226 h_arg_4308 h_arg_6441 hinv P hmono
    Inv_100 B hspec h_arg_4241 finite_place_sum_of_projective_image (SchemeConstructions_1.scheme_induction_rules_imply_locus_rule transformed_vector_eigenvalue)
    (SchemeConstructions_1.scheme_induction_rules_imply_algebra_rule transformed_vector_eigenvalue)
    (SchemeConstructions_1.resolution_of_scheme_induction transformed_vector_eigenvalue)
    (SchemeConstructions_1.scheme_induction_rules_imply_scheme_rule transformed_vector_eigenvalue)
    T hV hP hO L f E' hE hV' hP' h_loc_11135 hqc h_loc_15167

end SchemeBlowups

end SchemeGeometry_7

end
