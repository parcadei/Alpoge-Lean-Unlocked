import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.TransformPullbackCompatibility_M83154
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.PlaneInterpolationBound_M40628
import R.OrderLocusSubsetSupport_M99909
import R.StableUnderBaseChangedEndomorphism_M91027
import R.AppendObjRight_M78032
import R.BoundaryIdealFactorization_M28420
import R.IntegralLieBracketBasis_M20838
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M85715
import R.EventuallySiegelFamilyEstimate_M11996
import R.SchemeWithIdealCongr_M47791
import R.ResolutionStepOfSmooth_M49351
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.EmptyOrderLocusComap_M47902
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.SpecializationOfShift_M52668
import R.CartesianSchemeTowerMap_M00782
import R.ProperCenterBoundaryCompatibility_M89651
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

def induction_condition (P : ℕ → Prop) : Prop :=
  ∀ (R : SchemeOverField.{u}) (L : Type u) [Field L] [CharZero L] (f : R.base →+* L),
    R.theta_value_entry_nonvanishing → P R.dim →
    (∀ x : ↥R.scheme, ideal_order_at R.ideal x ≤ (R.mult : ℕ∞)) →
    (∀ hft : AlgebraicGeometry.LocallyOfFiniteType R.structure_morphism_to_spec, R.finite_type_ideal_condition hft) →
      (R.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing ∧
      P (R.stable_under_base_changed_endomorphism L f).dim ∧
      (∀ x : ↥(R.stable_under_base_changed_endomorphism L f).scheme,
        ideal_order_at (R.stable_under_base_changed_endomorphism L f).ideal x ≤ (R.mult : ℕ∞)) ∧
      (∀ hft : AlgebraicGeometry.LocallyOfFiniteType (R.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec,
        (R.stable_under_base_changed_endomorphism L f).finite_type_ideal_condition hft)

theorem SchemeOverField.base_change_boundary_length (S : SchemeOverField.{u}) (L : Type u) [Field L]
    (f : S.base →+* L) :
    (S.stable_under_base_changed_endomorphism L f).boundary.length = S.boundary.length := by
  have h : (S.stable_under_base_changed_endomorphism L f).boundary.length
      = (List.map (fun D => D.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)))
          S.boundary).length :=
    congrArg List.length (S.base_change_boundary L f)
  rw [h]
  simp

namespace SchemeFiber

private theorem lt_terminal_boundary_length (S : SchemeOverField.{u})
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h : (s.boundary s.length).length = S.boundary.length + s.length :=
    s.transform_boundary_length s.length le_rfl
  have h2 : (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length
      = S.boundary.length + s.length := by
    simp [h]
  rw [h2]
  omega

private theorem cartesian_tower_map_of_length_zero {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSequence_1 X') (s : BlowupSequence_1 X) (ht : t.length = 0) (hs : s.length = 0) :
    Nonempty (CartesianSchemeTowerMap g t s) :=
  ⟨{ comp := fun i hi =>
        eqToHom (congrArg t.extend_by_product (show i = 0 by omega)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.extend_by_product (show (0 : ℕ) = i by omega))
     comp_zero := by simp
     pullback := fun i hi => absurd hi (by omega)
     length_eq := by rw [ht, hs]
     center_eq := fun i hi => absurd hi (by omega) }⟩

private theorem ideal_tower_base_change_3
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : IdealSheafTowerWithProjections p I m E) (t : IdealSheafTowerWithProjections p' I' m' E')
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1) :
    t.length = s.length := by
  have h := D.length_eq
  rwa [IdealSheafTowerWithProjections.induced_tower_length, IdealSheafTowerWithProjections.induced_tower_length] at h

private def marked_ideal_compatibility
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : IdealSheafTowerWithProjections p I m E) (t : IdealSheafTowerWithProjections p' I' m' E')
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ s.obj i :=
  D.comp i (t.le_boundary_tower_length hi)

private theorem tower_base_change_initial
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : IdealSheafTowerWithProjections p I m E) (t : IdealSheafTowerWithProjections p' I' m' E')
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h0 : 0 ≤ t.length) :
    marked_ideal_compatibility s t D 0 h0 ≫ s.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

private theorem tower_ideal_transport {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : IdealSheafTowerWithProjections p I m E) (H : X.IdealSheafData) (a b : ℕ) (hab : a = b)
    (hh : s.obj a = s.obj b) :
    (SchemeGeometry_1.iterated_ideal_transform s H b).comap (eqToHom hh) = SchemeGeometry_1.iterated_ideal_transform s H a := by
  subst hab
  simp

private theorem tower_base_change_transition
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (exists_chain_preimage : AlgebraicGeometry.Flat g)
    (s : IdealSheafTowerWithProjections p I m E) (t : IdealSheafTowerWithProjections p' I' m' E')
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_mem_1729 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_loc_18819 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      SchemeGeometry_1.iterated_ideal_transform t (H.comap g) i
        = (SchemeGeometry_1.iterated_ideal_transform s H i).comap (marked_ideal_compatibility s t D i hi) := by
  have := exists_chain_preimage
  have hlen := ideal_tower_base_change_3 s t D
  intro i
  induction i with
  | zero =>
    intro hi
    rw [SchemeGeometry_1.iterated_transform_zero_1, SchemeGeometry_1.iterated_transform_zero_1,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      tower_base_change_initial s t D hi]
  | succ i ih =>
    intro hi
    have hlt : i < t.length := hi
    have hle : i ≤ t.length := le_of_lt hlt
    have := h_mem_1729 (i + 1) (by omega)
    have := h_loc_18819 (i + 1) (by omega)
    have h_loc_11130 : AlgebraicGeometry.Flat (marked_ideal_compatibility s t D i hle) :=
      D.flat_tower_component i (t.le_boundary_tower_length hle)
    have := h_loc_11130
    have hsq : IsPullback (marked_ideal_compatibility s t D (i + 1) hi) (t.map i) (s.map i)
        (marked_ideal_compatibility s t D i hle) := by
      have h := D.pullback i (t.lt_boundary_tower_length hlt)
      have key : ∀ (a : t.obj (i + 1) ⟶ t.obj i) (b : s.obj (i + 1) ⟶ s.obj i),
          a = t.map i → b = s.map i →
          IsPullback (marked_ideal_compatibility s t D (i + 1) hi) a b (marked_ideal_compatibility s t D i hle) →
          IsPullback (marked_ideal_compatibility s t D (i + 1) hi) (t.map i) (s.map i) (marked_ideal_compatibility s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (IdealSheafTowerWithProjections.boundary_tower_transition_eq t i)
        (IdealSheafTowerWithProjections.boundary_tower_transition_eq s i) h
    have hc : t.center i = (s.center i).comap (marked_ideal_compatibility s t D i hle) := by
      have h := D.center_eq i (t.lt_boundary_tower_length hlt)
      have key : ∀ (a : (t.obj i).IdealSheafData) (b : (s.obj i).IdealSheafData),
          a = t.center i → b = s.center i →
          a = b.comap (marked_ideal_compatibility s t D i hle) →
          t.center i = (s.center i).comap (marked_ideal_compatibility s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (IdealSheafTowerWithProjections.boundary_tower_center_eq t i)
        (IdealSheafTowerWithProjections.boundary_tower_center_eq s i) h
    have key := transform_pullback_compatibility (s.map i)
      (marked_ideal_compatibility s t D i hle) (t.map i) (marked_ideal_compatibility s t D (i + 1) hi) hsq (s.center i)
      (SchemeGeometry_1.iterated_ideal_transform s H i) (s.boundary_lt_eq i (by omega))
    rw [SchemeGeometry_1.iterated_transform_succ_1, SchemeGeometry_1.iterated_transform_succ_1, key, ih hle, hc]

private theorem tower_base_change_compatibility
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (exists_chain_preimage : AlgebraicGeometry.Flat g)
    (s : IdealSheafTowerWithProjections p I m E) (t : IdealSheafTowerWithProjections p' I' m' E')
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (h_mem_1729 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_loc_18819 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData)
    (top : t.obj t.length ⟶ s.obj s.length)
    (htop : top = marked_ideal_compatibility s t D t.length le_rfl
      ≫ eqToHom (congrArg s.obj (ideal_tower_base_change_3 s t D))) :
    SchemeGeometry_1.terminal_transform t (H.comap g)
      = (SchemeGeometry_1.terminal_transform s H).comap top := by
  have h1 := tower_base_change_transition exists_chain_preimage s t D h_mem_1729 h_loc_18819 H t.length le_rfl
  rw [SchemeGeometry_1.terminal_transform_eq_iterate, SchemeGeometry_1.terminal_transform_eq_iterate, htop,
    Scheme.IdealSheafData.comap_comp,
    tower_ideal_transport s H t.length s.length (ideal_tower_base_change_3 s t D)
      (congrArg s.obj (ideal_tower_base_change_3 s t D))]
  exact h1

private theorem boundary_compatibility_of_proper_center
    (hderiv : scheme_with_ideal_resolution_condition.{u}) (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T T' : SchemeOverField.{u}) (h_le_7061 : P T.dim) (h_loc_23183 : P T'.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_loc_13833 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))]
    (hV' : (S.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing)
    (h_loc_12522 : ∀ x : ↥(S.stable_under_base_changed_endomorphism L f).scheme,
      ideal_order_at (S.stable_under_base_changed_endomorphism L f).ideal x ≤ ((S.stable_under_base_changed_endomorphism L f).mult : ℕ∞))
    (h_arg_13095 : (S.stable_under_base_changed_endomorphism L f).dim ≤ T'.dim)
    (hbc : induction_condition.{u} P)
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (t : IdealSheafTowerWithProjections (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec (S.stable_under_base_changed_endomorphism L f).ideal
      (S.stable_under_base_changed_endomorphism L f).mult (S.stable_under_base_changed_endomorphism L f).boundary)
    (h_loc_16636 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structure_morphism_to_spec))
    (h_finite_37 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec))
    (D : CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (extra : List (s.obj s.length).IdealSheafData)
    (extra' : List (t.obj t.length).IdealSheafData)
    (h_arg_9261 : extra' = extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.terminal_tower_map)
    (keep j : ℕ)
    (hVc : (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).theta_value_entry_nonvanishing)
    (h_arg_1056 : (SchemeAlgebra.tower_terminal_scheme (S.stable_under_base_changed_endomorphism L f) t h_finite_37
      (SchemeConstructions.pullback_ideal_sheaf_list S L f s t D extra) keep).theta_value_entry_nonvanishing)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (SchemeConstructions.pullback_ideal_sheaf_list S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (hsep : ∀ Isr_100 ∈ (s.boundary s.length).take keep,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (Isr_100.support : Set ↥(s.obj s.length)) = ∅)
    (h_loc_24606 : ∀ Isr_100 ∈ (t.boundary t.length).take keep,
      order_at_least_locus (t.ideal t.length) (S.stable_under_base_changed_endomorphism L f).mult ∩
        (Isr_100.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      (SchemeGeometry_1.extend_tower_with_ideals hinv T' (fun S' _ i => A i S') (S.stable_under_base_changed_endomorphism L f) t extra'
        keep j).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => A i S') S s extra keep
        j).boundary_tower_of_maximal.toBlowupSequence_1) := by
  subst h_arg_9261
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hdim := h_loc_6437.terminal_boundary_extension_condition hV s h_loc_16636 extra keep h_loc_13833
  have h_le_2497 := h_loc_6437.terminal_boundary_extension_condition hV' t h_finite_37 (SchemeConstructions.pullback_ideal_sheaf_list S L f s t D extra) keep h_arg_13095
  have hP := hmono _ _ hdim h_le_7061
  have hP2 := hmono _ _ h_le_2497 h_loc_23183
  have h_loc_16075 : ∀ x : ↥(SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).scheme,
      ideal_order_at (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).ideal x
        ≤ ((SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).mult : ℕ∞) :=
    (SchemeOverField.order_bound_iff _).mp
      (SchemeConstructions.normalized_scheme_center h_loc_6437 S hV hm hO s h_loc_16636 extra keep hVc)
  have h_ne_112 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).structure_morphism_to_spec,
      (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep).finite_type_ideal_condition hft :=
    fun _ => SchemeConstructions.boundary_sequence_finite_type_criterion h_loc_6437 S hV hm hO s h_loc_16636 extra keep hVc
  obtain ⟨h_le_2148, hPb, h_arg_12961, h_loc_20842⟩ :=
    hbc (SchemeAlgebra.tower_terminal_scheme S s h_loc_16636 extra keep) L f hVc hP h_loc_16075 h_ne_112
  exact SchemeConstructions.field_extension_pullback S L f s t D hderiv h_loc_6437 hinv P A B j
    (hspec j) T T' extra keep h_loc_16636 h_finite_37 hV hm hO
    (SchemeModification.locally_noetherian_tower_obj h_loc_6437 S hV s) hV' h_loc_12522
    (SchemeModification.locally_noetherian_tower_obj h_loc_6437 (S.stable_under_base_changed_endomorphism L f) hV' t) hdim hP hVc hj hsep
    h_le_2497 hP2 h_arg_1056 hj' h_loc_24606 h_le_2148 hPb h_arg_12961 h_loc_20842

private theorem boundary_base_change_initial
    (hderiv : scheme_with_ideal_resolution_condition.{u}) (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T T' : SchemeOverField.{u}) (h_le_7061 : P T.dim) (h_loc_23183 : P T'.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_loc_13833 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))]
    (hV' : (S.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing)
    (h_loc_12522 : ∀ x : ↥(S.stable_under_base_changed_endomorphism L f).scheme,
      ideal_order_at (S.stable_under_base_changed_endomorphism L f).ideal x ≤ ((S.stable_under_base_changed_endomorphism L f).mult : ℕ∞))
    (h_arg_13095 : (S.stable_under_base_changed_endomorphism L f).dim ≤ T'.dim)
    (hbc : induction_condition.{u} P) :
    ∀ j : ℕ, j ≤ S.boundary.length →
      Nonempty (CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
        (SchemeGeometry_1.iterated_ideal_tower hinv T' (fun S' _ i => A i S')
          (S.stable_under_base_changed_endomorphism L f) j).boundary_tower_of_maximal.toBlowupSequence_1
        (SchemeGeometry_1.iterated_ideal_tower hinv T (fun S' _ i => A i S') S
          j).boundary_tower_of_maximal.toBlowupSequence_1) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [SchemeAlgebra.specialization_induction_step, SchemeAlgebra.specialization_induction_step]
    exact cartesian_tower_map_of_length_zero _ _ _
      (maximal_boundary_tower_length_zero _ _ _ _) (maximal_boundary_tower_length_zero _ _ _ _)
  | succ j ih =>
    intro hj
    obtain ⟨D⟩ := ih (by omega)
    rw [SchemeAlgebra.boundary_specialization_induction_step, SchemeAlgebra.boundary_specialization_induction_step]
    have h_loc_16636 := BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 S hV
      (SchemeGeometry_1.iterated_ideal_tower hinv T (fun S' _ i => A i S') S j) _ le_rfl
    have h_finite_37 := BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 (S.stable_under_base_changed_endomorphism L f) hV'
      (SchemeGeometry_1.iterated_ideal_tower hinv T' (fun S' _ i => A i S') (S.stable_under_base_changed_endomorphism L f) j) _ le_rfl
    exact boundary_compatibility_of_proper_center hderiv h_loc_6437 hinv P hmono A B hspec T T' h_le_7061 h_loc_23183 S
      hV hO h_loc_13833 L f hV' h_loc_12522 h_arg_13095 hbc _ _ h_loc_16636 h_finite_37 D [] [] rfl 0 j
      (SchemeModification.terminal_scheme_empty_boundary h_loc_6437 S hV _ h_loc_16636)
      (SchemeModification.terminal_scheme_empty_boundary h_loc_6437 (S.stable_under_base_changed_endomorphism L f) hV' _ h_finite_37)
      (lt_terminal_boundary_length S _ j (by omega))
      (lt_terminal_boundary_length (S.stable_under_base_changed_endomorphism L f) _ j
        (by rw [SchemeOverField.base_change_boundary_length]; omega))
      (SchemeModification.terminal_order_disjoint_take_zero S _) (SchemeModification.terminal_order_disjoint_take_zero (S.stable_under_base_changed_endomorphism L f) _)

private theorem boundary_base_change_step
    (hderiv : scheme_with_ideal_resolution_condition.{u}) (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T T' : SchemeOverField.{u}) (h_le_7061 : P T.dim) (h_loc_23183 : P T'.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_loc_13833 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))]
    (hV' : (S.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing)
    (h_loc_12522 : ∀ x : ↥(S.stable_under_base_changed_endomorphism L f).scheme,
      ideal_order_at (S.stable_under_base_changed_endomorphism L f).ideal x ≤ ((S.stable_under_base_changed_endomorphism L f).mult : ℕ∞))
    (h_arg_13095 : (S.stable_under_base_changed_endomorphism L f).dim ≤ T'.dim)
    (hbc : induction_condition.{u} P)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H)
    (h_arg_9574 : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    (h_le_7456 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (S.stable_under_base_changed_endomorphism L f).base (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec
        (S.stable_under_base_changed_endomorphism L f).ideal (S.stable_under_base_changed_endomorphism L f).mult
        (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))))
    (h_arg_14400 : ideal_sheaves_over_field (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec
      [H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))])
    (s : IdealSheafTowerWithProjections S.structure_morphism_to_spec S.ideal S.mult S.boundary)
    (t : IdealSheafTowerWithProjections (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec (S.stable_under_base_changed_endomorphism L f).ideal
      (S.stable_under_base_changed_endomorphism L f).mult (S.stable_under_base_changed_endomorphism L f).boundary)
    (D : CartesianSchemeTowerMap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      t.boundary_tower_of_maximal.toBlowupSequence_1 s.boundary_tower_of_maximal.toBlowupSequence_1)
    (hsep : ∀ Isr_100 ∈ (s.boundary s.length).take S.boundary.length,
      order_at_least_locus (s.ideal s.length) S.mult ∩ (Isr_100.support : Set ↥(s.obj s.length)) = ∅)
    (h_loc_24606 : ∀ Isr_100 ∈ (t.boundary t.length).take S.boundary.length,
      order_at_least_locus (t.ideal t.length) (S.stable_under_base_changed_endomorphism L f).mult ∩
        (Isr_100.support : Set ↥(t.obj t.length)) = ∅) :
    scheme_data_compatible (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      (SchemeGeometry_1.extend_tower_with_ideals hinv T' (fun S' _ i => A i S') (S.stable_under_base_changed_endomorphism L f) t
        [SchemeGeometry_1.terminal_transform t
          (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)))]
        S.boundary.length 0).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.extend_tower_with_ideals hinv T (fun S' _ i => A i S') S s
        [SchemeGeometry_1.terminal_transform s H] S.boundary.length 0).boundary_tower_of_maximal.toBlowupSequence_1 := by
  have := hV.membership_eq
  have := hV'.membership_eq
  have hlen : (S.stable_under_base_changed_endomorphism L f).boundary.length = S.boundary.length :=
    SchemeOverField.base_change_boundary_length S L f
  have h_loc_16636 := BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 S hV s _ le_rfl
  have h_finite_37 := BlowupSequence_2.projection_locally_of_finite_type h_loc_6437 (S.stable_under_base_changed_endomorphism L f) hV' t _
    le_rfl
  have h_mem_1729 := SchemeModification.locally_noetherian_tower_obj h_loc_6437 S hV s
  have h_loc_18819 := SchemeModification.locally_noetherian_tower_obj h_loc_6437 (S.stable_under_base_changed_endomorphism L f) hV' t
  have htop : SchemeConstructions.terminal_tower_map_1 S L f s t D
      = marked_ideal_compatibility s t D t.length le_rfl
        ≫ eqToHom (congrArg s.obj (ideal_tower_base_change_3 s t D)) :=
    D.terminal_tower_map_eq
  have hE : (SchemeGeometry_1.terminal_transform s H).comap (SchemeConstructions.terminal_tower_map_1 S L f s t D)
      = SchemeGeometry_1.terminal_transform t
        (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))) :=
    (tower_base_change_compatibility
      ‹AlgebraicGeometry.Flat (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))›
      s t D h_mem_1729 h_loc_18819 H (SchemeConstructions.terminal_tower_map_1 S L f s t D) htop).symm
  have h_loc_11801 : SchemeConstructions.pullback_ideal_sheaf_list S L f s t D [SchemeGeometry_1.terminal_transform s H]
      = [SchemeGeometry_1.terminal_transform t
          (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)))] := by
    show [(SchemeGeometry_1.terminal_transform s H).comap (SchemeConstructions.terminal_tower_map_1 S L f s t D)] = _
    rw [hE]
  have h_loc_18783 : ideal_sheaves_over_field (s.proj s.length ≫ S.structure_morphism_to_spec)
      ([SchemeGeometry_1.terminal_transform s H] ++ (s.boundary s.length).drop S.boundary.length) := by
    rw [SchemeGeometry_1.terminal_transform_eq_iterate]
    exact proper_center_of_order_condition h_loc_6437 S hV hO H hH s
      (BlowupSequence_2.initial_transform_over_field S s H h_arg_9574) s.length le_rfl
  have h_loc_14102 : ideal_sheaves_over_field (t.proj t.length ≫ (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec)
      (SchemeConstructions.pullback_ideal_sheaf_list S L f s t D [SchemeGeometry_1.terminal_transform s H] ++
        (t.boundary t.length).drop S.boundary.length) := by
    rw [h_loc_11801, SchemeGeometry_1.terminal_transform_eq_iterate, ← hlen]
    exact proper_center_of_order_condition h_loc_6437 (S.stable_under_base_changed_endomorphism L f) hV' h_loc_12522
      (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))) h_le_7456 t
      (BlowupSequence_2.initial_transform_over_field (S.stable_under_base_changed_endomorphism L f) t
        (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))) h_arg_14400) t.length le_rfl
  have h_loc_14446 := BlowupSequence_2.tower_boundary_extension h_loc_6437 S hV s h_loc_16636
    [SchemeGeometry_1.terminal_transform s H] S.boundary.length h_loc_18783
  have h_loc_2194 := BlowupSequence_2.tower_boundary_extension h_loc_6437 (S.stable_under_base_changed_endomorphism L f) hV' t h_finite_37
    (SchemeConstructions.pullback_ideal_sheaf_list S L f s t D [SchemeGeometry_1.terminal_transform s H]) S.boundary.length h_loc_14102
  obtain ⟨D2⟩ := boundary_compatibility_of_proper_center hderiv h_loc_6437 hinv P hmono A B hspec T T' h_le_7061
    h_loc_23183 S hV hO h_loc_13833 L f hV' h_loc_12522 h_arg_13095 hbc s t h_loc_16636 h_finite_37 D [SchemeGeometry_1.terminal_transform s H]
    [SchemeGeometry_1.terminal_transform t
      (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f)))]
    h_loc_11801.symm S.boundary.length 0 h_loc_14446 h_loc_2194 (by simp) (by simp [SchemeConstructions.pullback_ideal_sheaf_list]) hsep h_loc_24606
  exact D2.blowup_sequence_pullback_compatibility

theorem boundary_base_change_resolution
    (hderiv : scheme_with_ideal_resolution_condition.{u}) (h_loc_6437 : ProperCenterCondition.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T T' : SchemeOverField.{u}) (h_le_7061 : P T.dim) (h_loc_23183 : P T'.dim)
    (S : SchemeOverField.{u}) (hV : S.theta_value_entry_nonvanishing)
    (hO : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_loc_13833 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))]
    (hV' : (S.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing)
    (h_loc_12522 : ∀ x : ↥(S.stable_under_base_changed_endomorphism L f).scheme,
      ideal_order_at (S.stable_under_base_changed_endomorphism L f).ideal x ≤ ((S.stable_under_base_changed_endomorphism L f).mult : ℕ∞))
    (h_le_52 : (S.stable_under_base_changed_endomorphism L f).dim ≤ T'.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H)
    (h_arg_9574 : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    (h_le_7456 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (S.stable_under_base_changed_endomorphism L f).base (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec
        (S.stable_under_base_changed_endomorphism L f).ideal (S.stable_under_base_changed_endomorphism L f).mult
        (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))))
    (h_arg_14400 : ideal_sheaves_over_field (S.stable_under_base_changed_endomorphism L f).structure_morphism_to_spec
      [H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))])
    (hbc : induction_condition.{u} P) :
    scheme_data_compatible (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T' (fun S' _ i => A i S') (S.stable_under_base_changed_endomorphism L f)
        (H.comap (pullback.fst S.structure_morphism_to_spec
          (spec_map_of_field_hom S.base L f)))).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S') S H).boundary_tower_of_maximal.toBlowupSequence_1 := by
  have hlen : (S.stable_under_base_changed_endomorphism L f).boundary.length = S.boundary.length :=
    SchemeOverField.base_change_boundary_length S L f
  obtain ⟨D⟩ := boundary_base_change_initial hderiv h_loc_6437 hinv P hmono A B hspec T T'
    h_le_7061 h_loc_23183 S hV hO h_loc_13833 L f hV' h_loc_12522 h_le_52 hbc S.boundary.length le_rfl
  have h_loc_20218 := SchemeModification.induction_of_splitting_height h_loc_6437 hinv P hmono A B hspec T h_le_7061
    S hV hO h_loc_13833 H h_arg_9574 S.boundary.length le_rfl
  have h_loc_247 := SchemeModification.induction_of_splitting_height h_loc_6437 hinv P hmono A B hspec T'
    h_loc_23183 (S.stable_under_base_changed_endomorphism L f) hV' h_loc_12522 h_le_52
    (H.comap (pullback.fst S.structure_morphism_to_spec (spec_map_of_field_hom S.base L f))) h_arg_14400
    (S.stable_under_base_changed_endomorphism L f).boundary.length le_rfl
  rw [hlen] at h_loc_247
  rw [SchemeAlgebra.invariant_tower_eq_extension, SchemeAlgebra.invariant_tower_eq_extension, hlen]
  exact boundary_base_change_step hderiv h_loc_6437 hinv P hmono A B hspec T T' h_le_7061 h_loc_23183 S hV
    hO h_loc_13833 L f hV' h_loc_12522 h_le_52 hbc H hH h_arg_9574 h_le_7456 h_arg_14400
    (SchemeGeometry_1.iterated_ideal_tower hinv T (fun S' _ i => A i S') S S.boundary.length)
    (SchemeGeometry_1.iterated_ideal_tower hinv T' (fun S' _ i => A i S') (S.stable_under_base_changed_endomorphism L f)
      S.boundary.length)
    D (SchemeModification.terminal_order_locus_disjoint_boundary_prefix S _ S.boundary.length h_loc_20218.1)
    (SchemeModification.terminal_order_locus_disjoint_boundary_prefix (S.stable_under_base_changed_endomorphism L f) _ S.boundary.length h_loc_247.1)

end SchemeFiber

end SchemeGeometry_7

end
