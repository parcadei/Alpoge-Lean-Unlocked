import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.PlaneInterpolationBound_M40628
import R.MemSupportComapOfMemSupport_M17658
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.AppendObjRight_M78032
import R.BoundaryIdealFactorization_M28420
import R.EventuallySiegelFamilyEstimate_M11996
import R.IdealMorphismTransport_M92362
import R.CubicSplittingHeightTransfer_M17238
import R.TerminalBoundaryBound_M96559
import R.ProperCenterCondition_M47130
import R.CartesianSchemeTowerMap_M00782
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry_7

private theorem prod_map_comap {X Y : Scheme.{u}} (q : X ⟶ Y) (iterated_ratio_closure : List Y.IdealSheafData) :
    (iterated_ratio_closure.map (fun A => A.comap q)).prod = iterated_ratio_closure.prod.comap q := by
  induction iterated_ratio_closure with
  | nil => simp
  | cons a L ih => simp [AlgebraicGeometry.Scheme.IdealSheafData.ideal_sheaf_comap_mul, ih]

private theorem map_comap_comp_1 {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (l : List Z.IdealSheafData) :
    (l.map (fun A => A.comap h)).map (fun A => A.comap g) = l.map (fun A => A.comap (g ≫ h)) := by
  rw [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  simp

private theorem structure_map_index_congr {X Y Z : Scheme.{u}} (b : BlowupSequence_1 X) {i j : ℕ}
    (h : i = j) {σ : Z ⟶ b.extend_by_product i} {v : Z ⟶ Y} {g : Y ⟶ X}
    (hp : IsPullback σ v (b.structure_morphism_to_spec i) g) :
    IsPullback (σ ≫ eqToHom (congrArg (fun n => b.extend_by_product n) h)) v (b.structure_morphism_to_spec j) g := by
  subst h
  simpa using hp

private theorem boundary_eq_map_comap {X Y : Scheme.{u}} (g : Y ⟶ X)
    (adjoin_complex_parameters AnalyticParametrization : List X.IdealSheafData) (SplitInvariantFrame differential_growth_estimate : List Y.IdealSheafData) (keep : ℕ)
    (hE : SplitInvariantFrame = adjoin_complex_parameters.map (fun A => A.comap g)) (hB : differential_growth_estimate = AnalyticParametrization.map (fun A => A.comap g)) :
    SplitInvariantFrame ++ differential_growth_estimate.drop keep = (adjoin_complex_parameters ++ AnalyticParametrization.drop keep).map (fun A => A.comap g) := by
  subst hE
  subst hB
  rw [List.map_append, List.map_drop]

private theorem scheme_with_ideal_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData} (hI : I = I') (hm : m = m') (hE : E = E') :
    SchemeOverField.mk k X q I m E = SchemeOverField.mk k X q I' m' E' := by
  subst hI
  subst hm
  subst hE
  rfl

private theorem scheme_data_compatible_congr {X' X : Scheme.{u}} {g g' : X' ⟶ X} (h : g = g')
    {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (hd : scheme_data_compatible g t s) :
    scheme_data_compatible g' t s := by
  subst h
  exact hd

private theorem normalized_gap_basis_of_eq {T T' : SchemeOverField.{u}} (h : T = T') (wed_100 : T'.theta_value_entry_nonvanishing) :
    T.theta_value_entry_nonvanishing := by
  subst h
  exact wed_100

private theorem dim_prop_of_eq (P : ℕ → Prop) {T T' : SchemeOverField.{u}} (h : T = T')
    (hp : P T'.dim) : P T.dim := by
  subst h
  exact hp

private theorem admissible_of_eq {T T' : SchemeOverField.{u}} (h : T = T')
    (ho : T'.admissible_scheme_with_ideal) : T.admissible_scheme_with_ideal := by
  subst h
  exact ho

private theorem lt_boundary_length_of_eq {T T' : SchemeOverField.{u}} (h : T = T') {j : ℕ}
    (hj : j < T'.boundary.length) : j < T.boundary.length := by
  subst h
  exact hj

private theorem finite_type_condition_of_eq {T T' : SchemeOverField.{u}} (h : T = T')
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec)
    (h_finite_90 : AlgebraicGeometry.LocallyOfFiniteType T'.structure_morphism_to_spec)
    (hd : T'.finite_type_ideal_condition h_finite_90) : T.finite_type_ideal_condition hft := by
  subst h
  exact hd

private theorem tower_compatibility_of_eq (A : scheme_parameter_type.{u})
    {T T' : SchemeOverField.{u}} (h : T = T')
    {X : Scheme.{u}} {B : BlowupSequence_1 X} {φ : T.scheme ⟶ X} {φ' : T'.scheme ⟶ X} (hφ : HEq φ φ')
    (hd : scheme_data_compatible φ (A T).toBlowupSequence_1 B) :
    scheme_data_compatible φ' (A T').toBlowupSequence_1 B := by
  subst h
  cases hφ
  exact hd

private def cast_cartesian_tower_map {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence_1 X'} {s s' : BlowupSequence_1 X} (ht : t = t') (hs : s = s')
    (D : CartesianSchemeTowerMap g t s) : CartesianSchemeTowerMap g t' s' := by
  subst ht
  subst hs
  exact D

private theorem tower_transport_ideal {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    {a b : IdealSheafTowerWithProjections p I m E} {a' b' : IdealSheafTowerWithProjections p' I' m' E'}
    (ha : a = b) (ha' : a' = b')
    (H : scheme_data_compatible g a'.boundary_tower_of_maximal.toBlowupSequence_1 a.boundary_tower_of_maximal.toBlowupSequence_1) :
    scheme_data_compatible g b'.boundary_tower_of_maximal.toBlowupSequence_1 b.boundary_tower_of_maximal.toBlowupSequence_1 := by
  subst ha
  subst ha'
  exact H

def scheme_with_ideal_resolution_condition : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    (X Y : Scheme.{u}) (elimination_ideal : X ⟶ Spec (CommRingCat.of k)) (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth elimination_ideal] [AlgebraicGeometry.LocallyOfFiniteType elimination_ideal]
    [AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex] [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (q : Y ⟶ X),
    IsPullback q self_adjoint_lie_projection_reindex elimination_ideal (spec_map_of_field_hom k L f) →
      ∀ (r : ℕ) (I : X.IdealSheafData),
        iterate_ideal_sheaf_1 L self_adjoint_lie_projection_reindex r (I.comap q) = (iterate_ideal_sheaf_1 k elimination_ideal r I).comap q

theorem smooth_field_change (hderiv : scheme_with_ideal_resolution_condition.{u})
    (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    {X Y : Scheme.{u}} (elimination_ideal : X ⟶ Spec (CommRingCat.of k)) (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth elimination_ideal] [AlgebraicGeometry.LocallyOfFiniteType elimination_ideal]
    [AlgebraicGeometry.Smooth self_adjoint_lie_projection_reindex] [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
    (q : Y ⟶ X) (hq : IsPullback q self_adjoint_lie_projection_reindex elimination_ideal (spec_map_of_field_hom k L f))
    (I : X.IdealSheafData) (m : ℕ) :
    relative_ideal_filtration L self_adjoint_lie_projection_reindex (I.comap q) m = (relative_ideal_filtration k elimination_ideal I m).comap q := by
  rw [relative_filtration_eq_coefficient_ideal, relative_filtration_eq_coefficient_ideal, coefficient_ideal_eq_supremum, coefficient_ideal_eq_supremum, Scheme.IdealSheafData.comap_i_sup]
  refine iSup_congr fun c => ?_
  rw [← prod_map_comap q, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  simp [Function.comp_apply, hderiv k L f X Y elimination_ideal self_adjoint_lie_projection_reindex q hq r I,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]

namespace IdealSheafTowerWithProjections

theorem tower_transport_boundary {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (s : IdealSheafTowerWithProjections p I m E)
    (u : IdealSheafTowerWithProjections (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (s' : IdealSheafTowerWithProjections p' I' m' E')
    (u' : IdealSheafTowerWithProjections (s'.proj s'.length ≫ p') (s'.ideal s'.length) m'
      (s'.boundary s'.length))
    (hinv : IdealSheafLocusInvariance.{u})
    (D : CartesianSchemeTowerMap g s'.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (D' : CartesianSchemeTowerMap D.terminal_tower_map u'.boundary_tower_of_maximal.toBlowupSequence_1 u.boundary_tower_of_maximal.toBlowupSequence_1) :
    scheme_data_compatible g ((s'.append_reindexed_tower_maps u' hinv).boundary_tower_of_maximal.toBlowupSequence_1)
      ((s.append_reindexed_tower_maps u hinv).boundary_tower_of_maximal.toBlowupSequence_1) :=
  SchemeGeometry_7.compare_ideal_boundary_towers (g := g) s.toSchemeTowerOver u.toSchemeTowerOver s'.toSchemeTowerOver
    u'.toSchemeTowerOver D D'

end IdealSheafTowerWithProjections

namespace SchemeConstructions

variable (S : SchemeOverField.{u}) (L : Type u) [Field L] (f : S.base →+* L)
  (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
  (t : IdealSheafTowerWithProjections (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec (S.stable_under_base_changed_endomorphism L f).ideal
      (S.stable_under_base_changed_endomorphism L f).mult (S.stable_under_base_changed_endomorphism L f).boundary)

theorem length_eq_of_maximal_compatible
    (D : CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1) :
    t.length = s.length := by
  have h : t.boundary_tower_of_maximal.length = s.boundary_tower_of_maximal.length := D.length_eq
  rw [IdealSheafTowerWithProjections.induced_tower_length, IdealSheafTowerWithProjections.induced_tower_length] at h
  exact h

noncomputable def terminal_tower_map_1
    (D : CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1) :
    t.obj t.length ⟶ s.obj s.length :=
  D.terminal_tower_map

theorem comparison_eq_terminal_tower_map
    (D : CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1) :
    terminal_tower_map_1 S L f s t D = D.terminal_tower_map := rfl

@[reducible] noncomputable def pullback_ideal_sheaf_list
    (D : CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (iterated_ratio_closure : List (s.obj s.length).IdealSheafData) : List (t.obj t.length).IdealSheafData :=
  iterated_ratio_closure.map (fun A => A.comap (terminal_tower_map_1 S L f s t D))

theorem field_extension_pullback
    (D : CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    [CharZero L]
    [AlgebraicGeometry.Flat (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))]
    (hderiv : scheme_with_ideal_resolution_condition.{u}) (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (A : ℕ → scheme_parameter_type.{u}) (subgroup_coefficient_ring : scheme_parameter_type.{u}) (j : ℕ)
    (hspec : BoundaryBaseChangeCompatibility P j (A j) subgroup_coefficient_ring)
    (T T' : SchemeOverField.{u})
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec))
    (hV : S.theta_value_entry_nonvanishing) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_mem_1729 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (S.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing)
    (h_loc_12522 : ∀ x : ↥(S.stable_under_base_changed_endomorphism L f).scheme,
      ideal_order_at (S.stable_under_base_changed_endomorphism L f).ideal x ≤ ((S.stable_under_base_changed_endomorphism L f).mult : ℕ∞))
    (h_loc_18819 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).dim ≤ T.dim)
    (hP : P (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).dim)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).theta_value_entry_nonvanishing)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ Isr_100 ∈ (s.boundary s.length).take keep,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (Isr_100.support : Set ↥(s.obj s.length)) = ∅)
    (h_le_52 : (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep).dim ≤ T'.dim)
    (hP' : P (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep).dim)
    (h_arg_1056 : (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep).theta_value_entry_nonvanishing)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (pullback_ideal_sheaf_list S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (h_loc_24606 : ∀ Isr_100 ∈ (t.boundary t.length).take keep,
      order_at_least_locus (t.ideal t.length) (S.stable_under_base_changed_endomorphism L f).mult ∩
        (Isr_100.support : Set ↥(t.obj t.length)) = ∅)
    (h_le_2148 : ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing)
    (hPb : P ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).dim)
    (h_arg_12961 : ∀ x : ↥((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).scheme,
      ideal_order_at ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).ideal x ≤
        ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).mult : ℕ∞))
    (h_loc_20842 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).structure_morphism_to_spec,
      ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).finite_type_ideal_condition hft) :
    Nonempty (CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      (SchemeGeometry_1.extend_tower_with_ideals hinv T' (fun S' _ i => A i S') (S.stable_under_base_changed_endomorphism L f) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map)
        keep j).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => A i S') S s extra keep
        j).boundary_tower_of_maximal.toBlowupSequence_1) := by
  classical
  have hlen : t.length = s.length := length_eq_of_maximal_compatible S L f s t D
  have hm' : 1 ≤ (S.stable_under_base_changed_endomorphism L f).mult := hm
  have hbe : pullback_ideal_sheaf_list S L f s t D extra = extra.map (fun A => A.comap D.terminal_tower_map) := rfl
  obtain ⟨h_loc_20576, heq1, -⟩ :=
    SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T P A subgroup_coefficient_ring j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) S hV hm hO s extra keep h_loc_16636 hdim hP hVc hj hsep
  obtain ⟨h_loc_10163, heq2, -⟩ :=
    SchemeConstructions.specialization_by_dimension_induction h_loc_6437 hinv T' P A subgroup_coefficient_ring j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) (S.stable_under_base_changed_endomorphism L f) hV' hm' h_loc_12522 t (pullback_ideal_sheaf_list S L f s t D extra) keep
      h_finite_37 h_le_52 hP' h_arg_1056 hj' h_loc_24606
  have hcz : CharZero S.base := hV.charZero
  have h_loc_19224 : AlgebraicGeometry.Smooth
      ((s.proj s.length ≫ S.structure_morphism_to_spec : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    hVc.smooth
  have h_loc_13707 : AlgebraicGeometry.Smooth
      ((t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    h_arg_1056.smooth
  have h_finite_19 : AlgebraicGeometry.LocallyOfFiniteType
      ((s.proj s.length ≫ S.structure_morphism_to_spec : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    h_loc_16636
  have h_finite_28 : AlgebraicGeometry.LocallyOfFiniteType
      ((t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    h_finite_37
  have hbase : IsPullback (D.comp t.length le_rfl)
      (t.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec t.length)
      (s.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec t.length)
      (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)) :=
    tower_map_compatibility
      (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1 t.length D.comp D.comp_zero D.pullback
      t.length le_rfl
  have h_loc_18359 := structure_map_index_congr s.boundary_tower_of_maximal.toBlowupSequence_1 hlen hbase
  have h_loc_13582 := h_loc_18359.paste_vert
    (IsPullback.of_hasPullback S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
  have e1 : t.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec t.length = t.proj t.length :=
    IdealSheafTowerWithProjections.boundary_tower_structure_map t t.length
  have e2 : s.boundary_tower_of_maximal.toBlowupSequence_1.structure_morphism_to_spec s.length = s.proj s.length :=
    IdealSheafTowerWithProjections.boundary_tower_structure_map s s.length
  have hsq : IsPullback D.terminal_tower_map (t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec)
      (s.proj s.length ≫ S.structure_morphism_to_spec) (spec_map_of_field_hom S.base L f) := by
    rw [← e1, ← e2]
    exact h_loc_13582
  have h_le_7972 : IsPullback D.terminal_tower_map (t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec)
      (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec
      (spec_map_of_field_hom (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).base L f) := hsq
  obtain ⟨ι, hfst, hsnd⟩ :
      ∃ e : t.obj t.length ≅ pullback (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).base L f),
        (e.hom ≫ pullback.fst (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec
            (spec_map_of_field_hom (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).base L f) = D.terminal_tower_map) ∧
          (e.hom ≫ pullback.snd (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec
              (spec_map_of_field_hom (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).base L f)
            = t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec) :=
    ⟨h_le_7972.isoPullback, h_le_7972.isoPullback_hom_fst, h_le_7972.isoPullback_hom_snd⟩
  have h_loc_4989 : IsIso ι.hom := inferInstance
  have h_loc_14907 : AlgebraicGeometry.Smooth ι.hom := inferInstance
  have h_surj_24 : AlgebraicGeometry.Surjective ι.hom := inferInstance
  have height_ratio_le := (IdealSheafTowerWithProjections.tower_ideal_conditions s).exists_pow_eq_point
  have hpi := IdealSheafTowerWithProjections.exists_transform_factor (d := s.toSchemeTowerOver) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)) t D height_ratio_le
    t.length le_rfl
  have hpb := IdealSheafTowerWithProjections.flat_tower_transform_compatibility (d := s.toSchemeTowerOver) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)) t D h_mem_1729 h_loc_18819
    t.length le_rfl
  have projection_intertwines_matrix : IdealSheafTowerWithProjections.tower_component_map (q := (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec)
      (g := pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)) (I := S.ideal) (m := S.mult)
      (E := S.boundary) (d := s.toSchemeTowerOver) t D t.length le_rfl ≫
        eqToHom (congrArg (fun n => s.obj n) hlen) = D.terminal_tower_map := rfl
  have h_loc_1228 : t.ideal t.length = (s.ideal s.length).comap D.terminal_tower_map := by
    refine hpi.trans ?_
    rw [IdealSheafTowerWithProjections.ideal_transform_eq_stage_ideal s t.length (le_of_eq hlen),
      IdealSheafTowerWithProjections.ideal_eq_comap_of_index_eq s hlen, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => (s.ideal s.length).comap q) projection_intertwines_matrix
  have h_loc_25229 : t.boundary t.length
      = (s.boundary s.length).map (fun A => A.comap D.terminal_tower_map) := by
    refine hpb.trans ?_
    rw [IdealSheafTowerWithProjections.transform_ideal_list_eq_boundary s t.length (le_of_eq hlen),
      IdealSheafTowerWithProjections.boundary_eq_map_of_index_eq s hlen, List.map_map]
    refine List.map_congr_left fun A _ => ?_
    simp only [Function.comp_apply, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => A.comap q) projection_intertwines_matrix
  have h_loc_20128 := smooth_field_change hderiv S.base L f
    (s.proj s.length ≫ S.structure_morphism_to_spec) (t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec)
    D.terminal_tower_map hsq (s.ideal s.length) S.mult
  have local_valuation_transfer_of_variable_family : (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
        (pullback_ideal_sheaf_list S L f s t D extra) keep).ideal
      = ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).ideal.comap ι.hom := by
    have hA : ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).ideal.comap ι.hom
        = (SchemeConstructions.terminal_ideal_sheaf_1 S s h_loc_16636).comap D.terminal_tower_map := by
      refine Eq.trans (congrArg (fun I => I.comap ι.hom)
        (SchemeOverField.base_change_ideal_eq_comap (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep) L f)) ?_
      refine Eq.trans (Scheme.IdealSheafData.comap_comp _ _ _).symm ?_
      refine Eq.trans (congrArg
        (fun m => (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).ideal.comap m) hfst) ?_
      exact congrArg (fun I => I.comap D.terminal_tower_map)
        (SchemeConstructions.terminal_scheme_with_extra_boundary S s h_loc_16636 extra keep)
    have hB : (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
          (pullback_ideal_sheaf_list S L f s t D extra) keep).ideal
        = (SchemeConstructions.terminal_ideal_sheaf_1 S s h_loc_16636).comap D.terminal_tower_map := by
      rw [SchemeConstructions.terminal_scheme_with_extra_boundary (S.stable_under_base_changed_endomorphism L f) t h_finite_37 (pullback_ideal_sheaf_list S L f s t D extra) keep,
        SchemeConstructions.terminal_ideal_eq_1 (S.stable_under_base_changed_endomorphism L f) t h_finite_37, SchemeConstructions.terminal_ideal_eq_1 S s h_loc_16636,
        h_loc_1228]
      exact h_loc_20128
    exact hB.trans hA.symm
  have noe_100 : (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
        (pullback_ideal_sheaf_list S L f s t D extra) keep).boundary
      = (((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).boundary).map
          (fun Isr_100 => Isr_100.comap ι.hom) := by
    have r1 : (((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).boundary).map
          (fun Isr_100 => Isr_100.comap ι.hom)
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.terminal_tower_map) := by
      refine Eq.trans (congrArg (fun l => l.map (fun Isr_100 => Isr_100.comap ι.hom))
        (SchemeOverField.base_change_boundary
          (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep) L f)) ?_
      refine Eq.trans (map_comap_comp_1 ι.hom
        (pullback.fst (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec
          (spec_map_of_field_hom (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).base L f))
        (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).boundary) ?_
      refine Eq.trans (congrArg (fun m =>
        (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).boundary.map
          (fun A => A.comap m)) hfst) ?_
      exact congrArg (fun l => l.map (fun A => A.comap D.terminal_tower_map))
        (SchemeAlgebra.terminal_boundary_bound S s h_loc_16636 extra keep)
    have r2 : (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
          (pullback_ideal_sheaf_list S L f s t D extra) keep).boundary
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.terminal_tower_map) := by
      refine Eq.trans (SchemeAlgebra.terminal_boundary_bound (S.stable_under_base_changed_endomorphism L f) t h_finite_37
        (pullback_ideal_sheaf_list S L f s t D extra) keep) ?_
      exact boundary_eq_map_comap D.terminal_tower_map extra (s.boundary s.length)
        (pullback_ideal_sheaf_list S L f s t D extra) (t.boundary t.length) keep hbe h_loc_25229
    exact r2.trans r1.symm
  have h_loc_653 : ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).pullback_scheme_data
        (t.obj t.length)
        (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
          (pullback_ideal_sheaf_list S L f s t D extra) keep).structure_morphism_to_spec ι.hom
      = SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37 (pullback_ideal_sheaf_list S L f s t D extra) keep :=
    scheme_with_ideal_congr _ local_valuation_transfer_of_variable_family.symm rfl noe_100.symm
  have h_finite_124 : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec := hVc.membership_eq
  have h_loc_15053 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).admissible_scheme_with_ideal :=
    SchemeConstructions.normalized_scheme_center h_loc_6437 S hV hm hO s h_loc_16636 extra keep hVc
  have hD1 : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).finite_type_ideal_condition h_finite_124 :=
    SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S hV hm hO s h_loc_16636 extra keep hVc
  have hj1 : j < (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).boundary.length :=
    lt_of_lt_of_eq hj (congrArg List.length
      (SchemeAlgebra.terminal_boundary_bound S s h_loc_16636 extra keep)).symm
  have h_loc_8112 : ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).admissible_scheme_with_ideal :=
    (SchemeOverField.order_bound_iff _).mpr h_arg_12961
  have h_loc_3865 : ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).boundary.length
      = (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).boundary.length :=
    (congrArg List.length
      (SchemeOverField.base_change_boundary (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep) L f)).trans
      (List.length_map _)
  have h_lt_456 :
      j < ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f).boundary.length :=
    lt_of_lt_of_eq hj1 h_loc_3865.symm
  have hbc := hspec.normalized_basis_field_extension (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep)
    hVc hP h_loc_15053 hD1 hj1 L f h_le_2148 hPb h_loc_8112 (h_loc_20842 h_le_2148.membership_eq) h_lt_456
  have h_loc_2182 : (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep).admissible_scheme_with_ideal :=
    SchemeConstructions.normalized_scheme_center h_loc_6437 (S.stable_under_base_changed_endomorphism L f) hV' hm' h_loc_12522 t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep h_arg_1056
  have h_loc_24079 : (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep).finite_type_ideal_condition h_arg_1056.membership_eq :=
    SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 (S.stable_under_base_changed_endomorphism L f) hV' hm' h_loc_12522 t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep h_arg_1056
  have hj2 : j < (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep).boundary.length :=
    lt_of_lt_of_eq hj' (congrArg List.length
      (SchemeAlgebra.terminal_boundary_bound (S.stable_under_base_changed_endomorphism L f) t h_finite_37
        (pullback_ideal_sheaf_list S L f s t D extra) keep)).symm
  have h_loc_2628 := @BoundaryBaseChangeCompatibility.smooth_pullback_dimension_property P j (A j) subgroup_coefficient_ring hspec
    ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f) h_le_2148 hPb h_loc_8112
    (h_loc_20842 h_le_2148.membership_eq) h_lt_456 (t.obj t.length)
    (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep).structure_morphism_to_spec
    ι.hom h_loc_14907 h_surj_24 hsnd
    (normalized_gap_basis_of_eq h_loc_653 h_arg_1056) (dim_prop_of_eq P h_loc_653 hP')
    (admissible_of_eq h_loc_653 h_loc_2182)
    (finite_type_condition_of_eq h_loc_653 _ _ h_loc_24079)
    (lt_boundary_length_of_eq h_loc_653 hj2)
  have h_loc_20336 : scheme_data_compatible ι.hom
      (A j (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
        (pullback_ideal_sheaf_list S L f s t D extra) keep)).toBlowupSequence_1
      (A j ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).stable_under_base_changed_endomorphism L f)).toBlowupSequence_1 :=
    tower_compatibility_of_eq (A j) h_loc_653 (HEq.refl ι.hom) h_loc_2628
  have hcomp := scheme_data_compatible_congr hfst (h_loc_20336.comp hbc)
  have h_ne_zero_9 := (hcomp.scheme_data_compatible_of_equivalent (SchemeTowerOver.tower_of_centers_compatible _).symm).scheme_data_of_compatible_sequence
    (SchemeTowerOver.tower_of_centers_compatible _).symm
  have number_field_polynomial_4 := SchemeTowerOver.associated_tower_eq
    (SchemeTowerOver.to_scheme_tower (A j (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep)).toBlowupSequence_1)
    (s.proj s.length ≫ S.structure_morphism_to_spec) (s.ideal s.length) S.mult (s.boundary s.length) h_loc_20576
  have double_block_equiv_1 := SchemeTowerOver.associated_tower_eq
    (SchemeTowerOver.to_scheme_tower (A j (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
      (pullback_ideal_sheaf_list S L f s t D extra) keep)).toBlowupSequence_1)
    (t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec) (t.ideal t.length) (S.stable_under_base_changed_endomorphism L f).mult
    (t.boundary t.length) h_loc_10163
  have analytic_norm_bound_eq := cast_cartesian_tower_map double_block_equiv_1.symm number_field_polynomial_4.symm h_ne_zero_9.tower_map_condition
  have main := tower_transport_ideal heq1.symm heq2.symm
    (IdealSheafTowerWithProjections.tower_transport_boundary
      (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)) s _ t _ hinv D analytic_norm_bound_eq)
  exact ⟨main.tower_map_condition⟩

end SchemeConstructions

end SchemeGeometry_7

end
