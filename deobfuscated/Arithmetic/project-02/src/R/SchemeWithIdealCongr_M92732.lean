import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.SmoothChartLift_M09307
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.FlatBaseChangeCompatible_M04576
import R.TenVariableDegreeInduction_M28136
import R.CompatibleBlowupStep_M84508
import R.CompatibleBlowupStep_M64734
import R.FiniteBlowupSequenceOfRelation_M78985
import R.PlaneInterpolationBound_M40628
import R.OrderLocusSubsetSupport_M99909
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.EventuallySiegelFamilyEstimate_M85715
import R.IdealMorphismTransport_M92362
import R.IdealSpecializationAxioms_M37858
import R.CubicSplittingHeightTransfer_M17238
import R.FiniteTypeSchemeReduction_M23214
import R.CubicSplittingHeightTransfer_M97270
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.SmoothOfIsPullback_M58775
import R.CubicSplittingHeightTransfer_M15555
import R.GapIdealCenterAdmissibility_M35643
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

theorem compatible_of_lengths_zero {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (t : BlowupSequence_1 X') (s : BlowupSequence_1 X) (ht : t.length = 0) (hs : s.length = 0) :
    compatible_blowup_sequences φ t s := by
  refine compatible_of_trivial_center_pullbacks φ t s ht ?_
  intro i hi _ _
  exact absurd hi (by omega)

namespace SchemeConstructions_1

def transform_ideal_sheaves_1 {X : Scheme.{u}} (L : List X.IdealSheafData) : List X.IdealSheafData :=
  L.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem transform_sheaves_top_cons {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    transform_ideal_sheaves_1 ((⊤ : X.IdealSheafData) :: L) = transform_ideal_sheaves_1 L := by
  simp [transform_ideal_sheaves_1]

private theorem transform_ideal_sheaves_cons_1 {X : Scheme.{u}} {D : X.IdealSheafData}
    (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    transform_ideal_sheaves_1 (D :: L) = D :: transform_ideal_sheaves_1 L := by
  simp [transform_ideal_sheaves_1, hD]

theorem filter_comap_filter {X Y : Scheme.{u}} (f : Y ⟶ X) (L : List X.IdealSheafData) :
    transform_ideal_sheaves_1 (List.map (fun D => D.comap f) (transform_ideal_sheaves_1 L)) =
      transform_ideal_sheaves_1 (List.map (fun D => D.comap f) L) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      rw [transform_sheaves_top_cons, ih]
      simp only [List.map_cons, Scheme.IdealSheafData.comap_top]
      rw [transform_sheaves_top_cons]
    · rw [transform_ideal_sheaves_cons_1 hD]
      simp only [List.map_cons]
      by_cases hD' : D.comap f = ⊤
      · rw [hD', transform_sheaves_top_cons, transform_sheaves_top_cons, ih]
      · rw [transform_ideal_sheaves_cons_1 hD', transform_ideal_sheaves_cons_1 hD', ih]

noncomputable abbrev pullback_scheme_with_ideal_1 (S : SchemeOverField.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    SchemeOverField.{u} :=
  (S.pullback_scheme_data X' (q ≫ S.structure_morphism_to_spec) q).with_boundary
    (transform_ideal_sheaves_1 (S.pullback_scheme_data X' (q ≫ S.structure_morphism_to_spec) q).boundary)

def ideal_locus_dimension_induction (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → scheme_parameter_type.{u}) : Prop :=
  ∀ (h_arg_5373 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (h_arg_1177 : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (h_arg_489 : SchemeModification.tower_scheme_resolution_condition.{u})
    (h_arg_13362 : SchemeModification.boundary_resolution_condition_1.{u}),
    (∀ a b : ℕ, a ≤ b → P b → P a) →
    ∀ B : scheme_parameter_type.{u}, (∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B) →
      IdealSheafShiftPrinciple P A →
      ∀ T T' : SchemeOverField.{u}, P T.dim → P T'.dim →
        ∀ S : SchemeOverField.{u}, S.theta_value_entry_nonvanishing →
          (∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞)) →
          S.dim ≤ T.dim →
          ∀ H : S.scheme.IdealSheafData,
            (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
                ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H) →
            ideal_sheaves_over_field S.structure_morphism_to_spec [H] →
            (∀ D ∈ S.boundary, D ≠ ⊤) →
            ∀ {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q],
              (pullback_scheme_with_ideal_1 S q).theta_value_entry_nonvanishing →
              (pullback_scheme_with_ideal_1 S q).dim ≤ T'.dim →
              (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType (pullback_scheme_with_ideal_1 S q).structure_morphism_to_spec],
                  ideal_sheaf_order_condition_1 (pullback_scheme_with_ideal_1 S q).base
                    (pullback_scheme_with_ideal_1 S q).structure_morphism_to_spec (pullback_scheme_with_ideal_1 S q).ideal
                    (pullback_scheme_with_ideal_1 S q).mult (H.comap q)) →
              ideal_sheaves_over_field (pullback_scheme_with_ideal_1 S q).structure_morphism_to_spec [H.comap q] →
              compatible_blowup_sequences q
                (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T' (specialization_by_dimension A T') (pullback_scheme_with_ideal_1 S q)
                  (H.comap q)).boundary_tower_of_maximal.toBlowupSequence_1
                (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (specialization_by_dimension A T) S H).boundary_tower_of_maximal.toBlowupSequence_1

def dimension_specialization_condition (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → scheme_parameter_type.{u}) : Prop :=
  ∀ T : SchemeOverField.{u}, CubicSplittingHeightData P T →
    ∀ {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] (t : BlowupSequence_1 Y),
      t.length = 0 →
      order_at_least_locus (T.ideal.comap g) T.mult = (∅ : Set ↥Y) →
      compatible_blowup_sequences g t (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1

noncomputable abbrev pullback_with_boundary (T : SchemeOverField.{u}) {Y : Scheme.{u}}
    (specialize_first_variable : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : SchemeOverField.{u} :=
  ((SchemeGeometry_1.cubic_splitting_height_transfer T).pullback_scheme_data Y specialize_first_variable h).with_boundary (transform_ideal_sheaves_1 E')

theorem boundary_base_change_of_shift
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (h_arg_5734 : IdealSheafShiftPrinciple P A)
    (h_arg_6217 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (h_le_66 : SchemeModification.tower_scheme_resolution_condition.{u})
    (h_loc_5708 : SchemeModification.boundary_resolution_condition_1.{u})
    (T : SchemeOverField.{u}) (hP : P T.dim)
    (S : SchemeOverField.{u}) (wed_100 : S.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (hdim : S.dim ≤ T.dim)
    (H H' : S.scheme.IdealSheafData)
    (hH : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H)
    (h_arg_9574 : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    (h_le_7456 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H')
    (h_arg_14400 : ideal_sheaves_over_field S.structure_morphism_to_spec [H']) :
    (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (specialization_by_dimension A T) S H).boundary_tower_of_maximal.toBlowupSequence_1.isomorphic_blowup_sequences
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (specialization_by_dimension A T) S H').boundary_tower_of_maximal.toBlowupSequence_1 := by
  have h_loc_24505 : AlgebraicGeometry.Smooth (𝟙 S.scheme) := inferInstance
  have h_loc_748 : AlgebraicGeometry.Flat (𝟙 S.scheme) := inferInstance
  have h_surj_34 : AlgebraicGeometry.Surjective (𝟙 S.scheme) := inferInstance
  have h_finite_74 : AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec := wed_100.membership_eq
  have hpb : SchemeConstructions.pullback_scheme_with_ideal_along S (𝟙 S.scheme) = S := by
    simp [SchemeConstructions.pullback_scheme_with_ideal_along, SchemeOverField.pullback_scheme_data]
  have h_loc_14110 : (SchemeConstructions.pullback_scheme_with_ideal_along S (𝟙 S.scheme)).theta_value_entry_nonvanishing := by rw [hpb]; exact wed_100
  have h_le_8429 : (SchemeConstructions.pullback_scheme_with_ideal_along S (𝟙 S.scheme)).dim ≤ T.dim := by rw [hpb]; exact hdim
  have h_loc_11761 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeConstructions.pullback_scheme_with_ideal_along S (𝟙 S.scheme)).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (SchemeConstructions.pullback_scheme_with_ideal_along S (𝟙 S.scheme)).base
        (SchemeConstructions.pullback_scheme_with_ideal_along S (𝟙 S.scheme)).structure_morphism_to_spec
        (SchemeConstructions.pullback_scheme_with_ideal_along S (𝟙 S.scheme)).ideal
        (SchemeConstructions.pullback_scheme_with_ideal_along S (𝟙 S.scheme)).mult H := by
    intro inst
    exact compare_ideals_over_field hpb inst h_finite_74 H H HEq.rfl (@hH h_finite_74)
  have h_loc_20031 : ideal_sheaves_over_field (SchemeConstructions.pullback_scheme_with_ideal_along S (𝟙 S.scheme)).structure_morphism_to_spec [H] :=
    ideal_list_property_of_comparison hpb [H] [H] HEq.rfl h_arg_9574
  have hA := SchemeModification.specialization_of_downward_closed h_arg_6217 combine_arithmetic_bounds h_le_66 h_loc_5708 hinv P hmono A B hspec
    T hP S wed_100 h_loc_11950 hdim H hH h_arg_9574 (𝟙 S.scheme) h_loc_14110 h_le_8429 H h_loc_11761 h_loc_20031
  have hB := SchemeModification.specialization_of_downward_closed h_arg_6217 combine_arithmetic_bounds h_le_66 h_loc_5708 hinv P hmono A B hspec
    T hP S wed_100 h_loc_11950 hdim H' h_le_7456 h_arg_14400 (𝟙 S.scheme) h_loc_14110 h_le_8429 H h_loc_11761 h_loc_20031
  exact hA.ten_variable_degree_induction hB (BlowupSequence_1.blowup_sequence_compatible_refl _)

private theorem list_comap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap f) (List.map (fun D => D.comap g) L)
      = List.map (fun D => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  exact List.map_congr_left (fun D _ => (Scheme.IdealSheafData.comap_comp D f g).symm)

private theorem boundary_transfer_eq_filter (T : SchemeOverField.{u}) :
    (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary = transform_ideal_sheaves_1 T.boundary := by
  rw [SchemeGeometry_1.reduced_boundary_eq_filter]
  exact List.filter_congr (fun D _ => congrArg _ (Subsingleton.elim _ _))

private theorem filter_eq_of_boundary_relation {X : Scheme.{u}} {L L' : List X.IdealSheafData}
    (hL : SchemeOverField.boundary_list_relation L L') : transform_ideal_sheaves_1 L = transform_ideal_sheaves_1 L' := by
  have hdn : ∀ D : X.IdealSheafData,
      (@decide (D ≠ ⊤) (Classical.propDecidable _))
        = !(@decide (D = ⊤) (Classical.propDecidable _)) :=
    fun D => @decide_not (D = ⊤) (Classical.propDecidable _) (Classical.propDecidable _)
  have hL' : List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L
      = List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L' := hL
  have h1 : transform_ideal_sheaves_1 L = List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L :=
    List.filter_congr (fun D _ => hdn D)
  have h2 : List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L' = transform_ideal_sheaves_1 L' :=
    List.filter_congr (fun D _ => (hdn D).symm)
  exact h1.trans (hL'.trans h2)

private theorem filter_comap_eq_of_boundary_relation {X Y : Scheme.{u}} (g : X ⟶ Y)
    {L L' : List Y.IdealSheafData}
    (hL : transform_ideal_sheaves_1 L = transform_ideal_sheaves_1 L') :
    transform_ideal_sheaves_1 (List.map (fun D => D.comap g) L)
      = transform_ideal_sheaves_1 (List.map (fun D => D.comap g) L') := by
  rw [← filter_comap_filter g L, ← filter_comap_filter g L', hL]

private theorem scheme_with_ideal_congr {k : Type u} [coordinate_bound_of_growth : Field k] {Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : Z.IdealSheafData} {m₁ m₂ : ℕ}
    {b₁ b₂ : List Z.IdealSheafData}
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hb : b₁ = b₂) :
    ({ base := k, instField := coordinate_bound_of_growth, scheme := Z, structure_morphism_to_spec := p₁, ideal := I₁, mult := m₁,
        boundary := b₁ } : SchemeOverField.{u}) =
      { base := k, instField := coordinate_bound_of_growth, scheme := Z, structure_morphism_to_spec := p₂, ideal := I₂, mult := m₂,
        boundary := b₂ } := by
  subst hp; subst hI; subst hm; subst hb; rfl

theorem boundary_relation_base_change (T : SchemeOverField.{u}) {Y : Scheme.{u}}
    (specialize_first_variable : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structure_morphism_to_spec = specialize_first_variable)
    (E' : List Y.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y specialize_first_variable h).boundary E')
    (h_loc_23073 : (SchemeGeometry_1.cubic_splitting_height_transfer T).theta_value_entry_nonvanishing)
    (h_loc_20292 : (pullback_with_boundary T specialize_first_variable h E').theta_value_entry_nonvanishing)
    [AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292)]
    [AlgebraicGeometry.Surjective
      (Limits.pullback.fst (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 ≫ h)
        (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))] :
    pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform (pullback_with_boundary T specialize_first_variable h E') h_loc_20292)
        (Limits.pullback.fst
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)) =
      pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)
        (Limits.pullback.snd
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)) := by
  subst hq
  have h_exists_120 :
      Limits.pullback.fst
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
        (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
      = Limits.pullback.snd
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
        SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 := Limits.pullback.condition
  have h_loc_5510 :
      (Limits.pullback.fst
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
        SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292) ≫ h
      = Limits.pullback.snd
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
        SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 :=
    (Category.assoc _ _ _).trans h_exists_120
  have hti : SchemeAlgebra.gap_basis_ideal (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292
      = (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).comap h := by
    have : AlgebraicGeometry.Smooth T.structure_morphism_to_spec := h_loc_23073.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.structure_morphism_to_spec := h_loc_23073.membership_eq
    have : AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.structure_morphism_to_spec) := h_loc_20292.membership_eq
    exact smooth_scheme_pullback T.base T.structure_morphism_to_spec h T.ideal T.mult
  have h_loc_10494 := congrArg (fun φ => φ ≫ T.structure_morphism_to_spec) h_loc_5510
  have eval2_smul_of_is_homogeneous :
      Limits.pullback.fst
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
        (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫
          (h ≫ T.structure_morphism_to_spec))
      = Limits.pullback.snd
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
        (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 ≫ T.structure_morphism_to_spec) :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (h_loc_10494.trans (Category.assoc _ _ _)))
  have ist_101 := congrArg (fun J => (J.comap
      (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292)).comap
      (Limits.pullback.fst
        (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
        (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))) hti
  have ite_101 :
      (((SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).comap h).comap
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292)).comap
        (Limits.pullback.fst
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
      = (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).comap
        (Limits.pullback.fst
            (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
            (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)) :=
    (congrArg (fun J => J.comap
        (Limits.pullback.fst
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)))
      (Scheme.IdealSheafData.comap_comp
        (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)
        (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292)
        h).symm).trans
      (Scheme.IdealSheafData.comap_comp
        (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) _ _).symm
  have ite_102 := congrArg
      (fun φ => (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).comap φ) h_exists_120
  have fou_104 :
      (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).comap
          (Limits.pullback.snd
              (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
              (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
            SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)
      = ((SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).comap
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)).comap
        (Limits.pullback.snd
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)) :=
    Scheme.IdealSheafData.comap_comp
      (SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) _ _
  have h_loc_13933 :
      ((SchemeAlgebra.gap_basis_ideal (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292).comap
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292)).comap
        (Limits.pullback.fst
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
      = ((SchemeAlgebra.gap_basis_ideal (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).comap
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)).comap
        (Limits.pullback.snd
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)) :=
    ist_101.trans (ite_101.trans (ite_102.trans fou_104))
  have h_loc_129 : transform_ideal_sheaves_1 E' = transform_ideal_sheaves_1 (List.map (fun D => D.comap h) T.boundary) :=
    (filter_eq_of_boundary_relation hE).symm
  have evr_100 :
      List.map (fun D => D.comap
          (Limits.pullback.fst
            (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
            (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)))
        (List.map (fun D => D.comap
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292))
          (transform_ideal_sheaves_1 E'))
      = List.map (fun D => D.comap
          (Limits.pullback.fst
              (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
              (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
            SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292))
          (transform_ideal_sheaves_1 E') := list_comap_comp _ _ _
  have hb :
      transform_ideal_sheaves_1 (List.map (fun D => D.comap
          (Limits.pullback.fst
            (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
            (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)))
        (List.map (fun D => D.comap
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292))
          (transform_ideal_sheaves_1 E')))
      = transform_ideal_sheaves_1 (List.map (fun D => D.comap
          (Limits.pullback.snd
            (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
            (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)))
        (List.map (fun D => D.comap
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
          (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary)) :=
    calc transform_ideal_sheaves_1 (List.map (fun D => D.comap
          (Limits.pullback.fst
            (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
            (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)))
        (List.map (fun D => D.comap
          (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292))
          (transform_ideal_sheaves_1 E')))
        = transform_ideal_sheaves_1 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
                (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
              SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292))
            (transform_ideal_sheaves_1 E')) := congrArg transform_ideal_sheaves_1 evr_100
      _ = transform_ideal_sheaves_1 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
                (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
              SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292))
            E') := filter_comap_filter _ _
      _ = transform_ideal_sheaves_1 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
                (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
              SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292))
            (List.map (fun D => D.comap h) T.boundary)) := filter_comap_eq_of_boundary_relation _ h_loc_129
      _ = transform_ideal_sheaves_1 (List.map (fun D => D.comap
            ((Limits.pullback.fst
                (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
                (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
              SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292) ≫ h))
            T.boundary) := congrArg transform_ideal_sheaves_1 (list_comap_comp _ h _)
      _ = transform_ideal_sheaves_1 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
                (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
              SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
            T.boundary) :=
          congrArg (fun φ => transform_ideal_sheaves_1 (List.map (fun D => D.comap φ) T.boundary)) h_loc_5510
      _ = transform_ideal_sheaves_1 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
                (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
              SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
            (transform_ideal_sheaves_1 T.boundary)) := (filter_comap_filter _ _).symm
      _ = transform_ideal_sheaves_1 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
                (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
              SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
            (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary) :=
          congrArg (fun L => transform_ideal_sheaves_1 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
                (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
              SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)) L))
            (boundary_transfer_eq_filter T).symm
      _ = transform_ideal_sheaves_1 (List.map (fun D => D.comap
            (Limits.pullback.snd
              (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T (h ≫ T.structure_morphism_to_spec) h E') h_loc_20292 ≫ h)
              (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)))
          (List.map (fun D => D.comap
            (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
            (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary)) :=
          congrArg transform_ideal_sheaves_1 (list_comap_comp _ _ _).symm
  exact scheme_with_ideal_congr eval2_smul_of_is_homogeneous h_loc_13933 rfl hb

private theorem filter_non_top_eq_transform {X : Scheme.{u}}
    (p : X.IdealSheafData → Bool) (hp : ∀ D : X.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (L : List X.IdealSheafData) : L.filter p = transform_ideal_sheaves_1 L := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      have hpf : p (⊤ : X.IdealSheafData) = false := by
        cases hb : p (⊤ : X.IdealSheafData) with
        | false => rfl
        | true => exact absurd ((hp ⊤).1 hb) (fun eva_108 => eva_108 rfl)
      rw [transform_sheaves_top_cons]
      simp [hpf, ih]
    · have exists_ad_nilpotent_eigenvector_of_row_pairings : p D = true := (hp D).2 hD
      rw [transform_ideal_sheaves_cons_1 hD]
      simp [exists_ad_nilpotent_eigenvector_of_row_pairings, ih]

private theorem transfer_eq_with_boundary (S : SchemeOverField.{u}) :
    SchemeGeometry_1.cubic_splitting_height_transfer S = S.with_boundary (transform_ideal_sheaves_1 S.boundary) := by
  rw [SchemeGeometry_1.normalize_boundary_eq_filter]
  exact congrArg S.with_boundary
    (filter_non_top_eq_transform _ (fun D => by simp) S.boundary)

private theorem transformed_list_ne_top {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ∀ D ∈ transform_ideal_sheaves_1 L, D ≠ ⊤ := by
  induction L with
  | nil =>
    intro D hD
    simp [transform_ideal_sheaves_1] at hD
  | cons C L ih =>
    intro D hD
    by_cases hC : C = ⊤
    · subst hC
      rw [transform_sheaves_top_cons] at hD
      exact ih D hD
    · rw [transform_ideal_sheaves_cons_1 hC] at hD
      rcases List.mem_cons.1 hD with h1 | h1
      · subst h1; exact hC
      · exact ih D h1

private theorem compatible_normalized_scheme_data (hinv : IdealSheafLocusInvariance.{u})
    (A : ℕ → scheme_parameter_type.{u}) {S₁ S₂ : SchemeOverField.{u}} (hS : S₁ = S₂)
    (hv₁ : S₁.theta_value_entry_nonvanishing) (hv₂ : S₂.theta_value_entry_nonvanishing) (e₁ : SchemeTowerOver S₁.scheme) (e₂ : SchemeTowerOver S₂.scheme)
    (hee : HEq e₁ e₂)
    (hd : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection S₁ hv₁)
        (SchemeAlgebra.transformed_ideal_tower S₁ hv₁ hinv (specialization_by_dimension A S₁)).blowup_sequence_of_tower_with_centers e₁.blowup_sequence_of_tower_with_centers) :
    scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection S₂ hv₂)
        (SchemeAlgebra.transformed_ideal_tower S₂ hv₂ hinv (specialization_by_dimension A S₂)).blowup_sequence_of_tower_with_centers e₂.blowup_sequence_of_tower_with_centers := by
  subst hS
  cases hee
  exact hd

private theorem splitting_height_data_congr {P : ℕ → Prop} {S₁ S₂ : SchemeOverField.{u}}
    (hS : S₁ = S₂) (hy : CubicSplittingHeightData P S₁) : CubicSplittingHeightData P S₂ := by
  subst hS
  exact hy

private theorem flat_surjective_comparison {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Flat h] {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    (hf₁ : AlgebraicGeometry.Flat c₁) (hs₁ : AlgebraicGeometry.Surjective c₁)
    (hf₂ : AlgebraicGeometry.Flat c₂) (hs₂ : AlgebraicGeometry.Surjective c₂)
    (t₁ : BlowupSequence_1 C₁) (t₂ : BlowupSequence_1 C₂) (s₁ : BlowupSequence_1 X) (s₂ : BlowupSequence_1 Y)
    (hd₁ : scheme_data_compatible c₁ t₁ s₁) (hd₂ : scheme_data_compatible c₂ t₂ s₂)
    (h_loc_23095 : ∀ i, i < t₂.length → t₂.center i ≠ ⊤)
    (hcomp : ∀ v v' : BlowupSequence_1 (Limits.pullback (c₂ ≫ h) c₁),
      scheme_data_compatible (Limits.pullback.fst (c₂ ≫ h) c₁) v t₂ →
      scheme_data_compatible (Limits.pullback.snd (c₂ ≫ h) c₁) v' t₁ →
      v.compatible_blowup_step.isomorphic_blowup_sequences v'.compatible_blowup_step) :
    compatible_blowup_sequences h s₂ s₁ := by
  have := hf₁
  have := hs₁
  have := hf₂
  have := hs₂
  have hfc : AlgebraicGeometry.Flat (c₂ ≫ h) :=
    CategoryTheory.MorphismProperty.comp_mem _ c₂ h inferInstance inferInstance
  have h_loc_21362 : AlgebraicGeometry.Flat (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have h_surj_9 : AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hw : scheme_data_compatible h (s₁.flat_pullback h) s₁ :=
    flat_base_change_compatible s₁ h
  refine (scheme_data_compatible.compatible_blowup_step_1 hw).finite_blowup_sequence_of_relation ?_
  have hu : scheme_data_compatible (c₂ ≫ h) (s₁.flat_pullback (c₂ ≫ h)) s₁ :=
    flat_base_change_compatible s₁ (c₂ ≫ h)
  have hu' : scheme_data_compatible c₂ (s₁.flat_pullback (c₂ ≫ h)) (s₁.flat_pullback h) :=
    hu.compatible_flat_pullback
  have wed_100 : scheme_data_compatible (Limits.pullback.fst (c₂ ≫ h) c₁)
      ((s₁.flat_pullback (c₂ ≫ h)).flat_pullback (Limits.pullback.fst (c₂ ≫ h) c₁))
      (s₁.flat_pullback (c₂ ≫ h)) := flat_base_change_compatible _ _
  have polynomial_span_condition_holds : scheme_data_compatible (Limits.pullback.fst (c₂ ≫ h) c₁)
      (t₂.flat_pullback (Limits.pullback.fst (c₂ ≫ h) c₁)) t₂ :=
    flat_base_change_compatible _ _
  have hv1 : scheme_data_compatible (Limits.pullback.snd (c₂ ≫ h) c₁)
      (t₁.flat_pullback (Limits.pullback.snd (c₂ ≫ h) c₁)) t₁ :=
    flat_base_change_compatible _ _
  have e1 : scheme_data_compatible (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      ((s₁.flat_pullback (c₂ ≫ h)).flat_pullback (Limits.pullback.fst (c₂ ≫ h) c₁)) s₁ :=
    (wed_100.comp hu).scheme_data_map_congr Limits.pullback.condition
  have e2 : scheme_data_compatible (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      (t₁.flat_pullback (Limits.pullback.snd (c₂ ≫ h) c₁)) s₁ := hv1.comp hd₁
  have spe_100 : ((s₁.flat_pullback (c₂ ≫ h)).flat_pullback
      (Limits.pullback.fst (c₂ ≫ h) c₁)).isomorphic_blowup_sequences
      (t₁.flat_pullback (Limits.pullback.snd (c₂ ≫ h) c₁)) := e1.plane_interpolation_bound e2
  have hmid : (s₁.flat_pullback (c₂ ≫ h)).compatible_blowup_step.isomorphic_blowup_sequences t₂.compatible_blowup_step :=
    scheme_data_compatible.ten_variable_degree_induction wed_100.compatible_blowup_step polynomial_span_condition_holds.compatible_blowup_step
      ((spe_100.compatible_blowup_step).trans (hcomp _ _ polynomial_span_condition_holds hv1).symm)
  have hfin : (s₁.flat_pullback h).compatible_blowup_step.isomorphic_blowup_sequences s₂.compatible_blowup_step :=
    scheme_data_compatible.ten_variable_degree_induction hu'.compatible_blowup_step hd₂.compatible_blowup_step hmid
  exact hfin.trans (BlowupSequence_1.compatible_step_of_nontrivial_centers s₂
    (fun i hi => hd₂.center_ne_top_of_compatible h_loc_23095 i hi))

private theorem smooth_surjective_comparison {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Smooth h]
    {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    [AlgebraicGeometry.Smooth c₁] [AlgebraicGeometry.Smooth c₂]
    [AlgebraicGeometry.Surjective c₁] :
    AlgebraicGeometry.Smooth (Limits.pullback.fst (c₂ ≫ h) c₁) ∧
      AlgebraicGeometry.Smooth (Limits.pullback.snd (c₂ ≫ h) c₁) ∧
        AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := by
  have hcc : AlgebraicGeometry.Smooth (c₂ ≫ h) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem splitting_height_transfer_pullback (S : SchemeOverField.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) :
    pullback_scheme_with_ideal_1 S q = SchemeGeometry_1.cubic_splitting_height_transfer (S.pullback_scheme_data X' (q ≫ S.structure_morphism_to_spec) q) :=
  (transfer_eq_with_boundary (S.pullback_scheme_data X' (q ≫ S.structure_morphism_to_spec) q)).symm

private theorem boundary_ne_top_of_eq {S₁ S₂ : SchemeOverField.{u}} (hS : S₁ = S₂)
    (hb : ∀ D ∈ S₁.boundary, D ≠ ⊤) : ∀ D ∈ S₂.boundary, D ≠ ⊤ := by
  subst hS
  exact hb

private theorem transformed_boundary_ne_top (S : SchemeOverField.{u}) (wed_100 : S.theta_value_entry_nonvanishing)
    [AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection S wed_100)]
    (hb : ∀ D ∈ S.boundary, D ≠ ⊤) :
    ∀ D ∈ (SchemeAlgebra.scheme_transform S wed_100).boundary, D ≠ ⊤ := by
  refine boundary_ne_top_of_eq (SchemeGeometry_4.normalized_projection_compatibility S wed_100).symm ?_
  intro D hD
  have analytic_norm_bound_eq : D ∈ List.map (fun D₀ : S.scheme.IdealSheafData =>
      D₀.comap (SchemeAlgebra.normalized_scheme_projection S wed_100)) S.boundary := hD
  obtain ⟨D₀, h_loc_8654, rfl⟩ := List.mem_map.1 analytic_norm_bound_eq
  exact (comap_ne_top_iff_of_surjective (SchemeAlgebra.normalized_scheme_projection S wed_100) D₀).2 (hb D₀ h_loc_8654)

private theorem transform_order_bound_1 (h_arg_6217 : _root_.SchemeGeometry_7.ProperCenterCondition.{u})
    (horder : iterated_coefficient_ideal_order_locus.{u}) (S : SchemeOverField.{u}) (wed_100 : S.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (hmax : NonemptyOrderLocus S.ideal S.mult) :
    ∀ x : ↥(SchemeAlgebra.scheme_transform S wed_100).scheme,
      ideal_order_at (SchemeAlgebra.scheme_transform S wed_100).ideal x
        ≤ ((SchemeAlgebra.scheme_transform S wed_100).mult : ℕ∞) := by
  have hlo_168 := SchemeAlgebra.gap_basis_ideal_compatibility S wed_100 (h_arg_6217.normalized_gap_condition_4 S wed_100 h_loc_11950)
  have h_le_1258 : (SchemeAlgebra.scheme_transform S wed_100).theta_value_entry_nonvanishing :=
    h_arg_6217.gap_basis_compatibility_2 S wed_100 h_loc_11950 hlo_168
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth S.structure_morphism_to_spec := wed_100.smooth
  have hft : AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec := wed_100.membership_eq
  have hcz : CharZero S.base := wed_100.charZero
  have h_loc_12189 : IsNoetherianRing S.base := inferInstance
  have h_loc_15101 : AlgebraicGeometry.Smooth (SchemeAlgebra.normalized_scheme_projection S wed_100) :=
    SchemeAlgebra.normalized_projection_smooth S wed_100
  have hs : 1 ≤ SchemeAlgebra.boundary_length_1 S := h_le_1258.one_le_mult
  have h_mem_1949 : marked_ideal_condition (SchemeAlgebra.gap_basis_ideal S wed_100) (SchemeAlgebra.boundary_length_1 S) :=
    horder.smooth_ideal_reduction S.base S.scheme S.structure_morphism_to_spec S.ideal S.mult wed_100.one_le_mult hmax
      (SchemeAlgebra.boundary_length_1 S) hs
  have h_loc_5845 : ∀ y : ↥S.scheme, ideal_order_at (SchemeAlgebra.gap_basis_ideal S wed_100) y
      ≤ ((SchemeAlgebra.boundary_length_1 S : ℕ) : ℕ∞) := h_mem_1949
  intro x
  show ideal_order_at ((SchemeAlgebra.gap_basis_ideal S wed_100).comap (SchemeAlgebra.normalized_scheme_projection S wed_100)) x
      ≤ ((SchemeAlgebra.boundary_length_1 S : ℕ) : ℕ∞)
  rw [ideal_order_at_smooth_comap S.base S.structure_morphism_to_spec (SchemeAlgebra.normalized_scheme_projection S wed_100)
    (SchemeAlgebra.gap_basis_ideal S wed_100) x]
  exact h_loc_5845 _

private theorem boundary_shift_compatibility
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (hshift : IdealSheafShiftPrinciple P A)
    (h_arg_6217 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (h_le_66 : SchemeModification.tower_scheme_resolution_condition.{u})
    (h_loc_5708 : SchemeModification.boundary_resolution_condition_1.{u})
    (h_loc_11417 : ideal_locus_dimension_induction hinv P A) (htv : normalized_gap_basis_transfer.{u})
    (S₁ S₂ : SchemeOverField.{u}) (hv₁ : S₁.theta_value_entry_nonvanishing) (hv₂ : S₂.theta_value_entry_nonvanishing)
    (hP₁ : P S₁.dim) (hP₂ : P S₂.dim)
    (h_loc_1124 : ∀ x : ↥S₁.scheme, ideal_order_at S₁.ideal x ≤ (S₁.mult : ℕ∞))
    (h_loc_3438 : ∀ x : ↥S₂.scheme, ideal_order_at S₂.ideal x ≤ (S₂.mult : ℕ∞))
    (h_arg_8278 : (order_at_least_locus S₁.ideal S₁.mult).Nonempty)
    (h_arg_7928 : (order_at_least_locus S₂.ideal S₂.mult).Nonempty)
    (h_le_8563 : ∀ D ∈ S₁.boundary, D ≠ ⊤) (h_arg_580 : ∀ D ∈ S₂.boundary, D ≠ ⊤)
    (h_arg_1739 : AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection S₁ hv₁))
    (h_arg_7231 : AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection S₂ hv₂))
    (h_loc_23644 : ∀ x : ↥(SchemeAlgebra.scheme_transform S₁ hv₁).scheme,
      ideal_order_at (SchemeAlgebra.scheme_transform S₁ hv₁).ideal x
        ≤ ((SchemeAlgebra.scheme_transform S₁ hv₁).mult : ℕ∞))
    (h_loc_14993 : ∀ x : ↥(SchemeAlgebra.scheme_transform S₂ hv₂).scheme,
      ideal_order_at (SchemeAlgebra.scheme_transform S₂ hv₂).ideal x
        ≤ ((SchemeAlgebra.scheme_transform S₂ hv₂).mult : ℕ∞))
    {Q : Scheme.{u}}
    (π₁ : Q ⟶ (SchemeAlgebra.scheme_transform S₁ hv₁).scheme)
    (π₂ : Q ⟶ (SchemeAlgebra.scheme_transform S₂ hv₂).scheme)
    (h_arg_9707 : AlgebraicGeometry.Smooth π₁) (h_arg_14237 : AlgebraicGeometry.Smooth π₂)
    (h_loc_13528 : pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂
      = pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁)
    (hqc : AlgebraicGeometry.QuasiCompact
      (π₁ ≫ (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec))
    (hdim : (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).dim ≤ S₂.dim)
    (v v' : BlowupSequence_1 Q)
    (h_loc_23247 : scheme_data_compatible π₂ v
      (SchemeAlgebra.transformed_ideal_tower S₂ hv₂ hinv (specialization_by_dimension A S₂)).blowup_sequence_of_tower_with_centers)
    (hvv' : scheme_data_compatible π₁ v'
      (SchemeAlgebra.transformed_ideal_tower S₁ hv₁ hinv (specialization_by_dimension A S₁)).blowup_sequence_of_tower_with_centers) :
    v.compatible_blowup_step.isomorphic_blowup_sequences v'.compatible_blowup_step := by
  have := hqc
  have := h_arg_1739
  have := h_arg_7231
  have := h_arg_9707
  have := h_arg_14237
  have h_loc_1326 := SchemeAlgebra.gap_basis_ideal_compatibility S₁ hv₁ (h_arg_6217.normalized_gap_condition_4 S₁ hv₁ h_loc_1124)
  have h_loc_6974 := SchemeAlgebra.gap_basis_ideal_compatibility S₂ hv₂ (h_arg_6217.normalized_gap_condition_4 S₂ hv₂ h_loc_3438)
  have h_loc_20618 : (SchemeAlgebra.scheme_transform S₁ hv₁).theta_value_entry_nonvanishing :=
    h_arg_6217.gap_basis_compatibility_2 S₁ hv₁ h_loc_1124 h_loc_1326
  have h_loc_1549 : (SchemeAlgebra.scheme_transform S₂ hv₂).theta_value_entry_nonvanishing :=
    h_arg_6217.gap_basis_compatibility_2 S₂ hv₂ h_loc_3438 h_loc_6974
  have : AlgebraicGeometry.Smooth (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec := h_loc_20618.smooth
  have : AlgebraicGeometry.Smooth (SchemeAlgebra.scheme_transform S₂ hv₂).structure_morphism_to_spec := h_loc_1549.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec := h_loc_20618.membership_eq
  have : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.scheme_transform S₂ hv₂).structure_morphism_to_spec := h_loc_1549.membership_eq
  have : CharZero (SchemeAlgebra.scheme_transform S₁ hv₁).base := h_loc_20618.charZero
  have : CharZero (SchemeAlgebra.scheme_transform S₂ hv₂).base := h_loc_1549.charZero
  have hm₁ : 1 ≤ (SchemeAlgebra.scheme_transform S₁ hv₁).mult := h_loc_20618.one_le_mult
  have hm₂ : 1 ≤ (SchemeAlgebra.scheme_transform S₂ hv₂).mult := h_loc_1549.one_le_mult
  have h_le_7377 : (SchemeAlgebra.scheme_transform S₁ hv₁).dim ≤ S₁.dim :=
    h_arg_6217.transform_dim_le S₁ hv₁
  have h_le_3466 : (SchemeAlgebra.scheme_transform S₂ hv₂).dim ≤ S₂.dim :=
    h_arg_6217.transform_dim_le S₂ hv₂
  have h_loc_14520 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (SchemeAlgebra.scheme_transform S₁ hv₁).base
        (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec
        (SchemeAlgebra.scheme_transform S₁ hv₁).ideal
        (SchemeAlgebra.scheme_transform S₁ hv₁).mult
        (SchemeAlgebra.normalized_gap_ideal S₁ hv₁) := by
    intro _inst
    exact h_arg_6217.transform_ideal_condition_1 S₁ hv₁ h_loc_1326
  have h_loc_16872 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (SchemeAlgebra.scheme_transform S₂ hv₂).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (SchemeAlgebra.scheme_transform S₂ hv₂).base
        (SchemeAlgebra.scheme_transform S₂ hv₂).structure_morphism_to_spec
        (SchemeAlgebra.scheme_transform S₂ hv₂).ideal
        (SchemeAlgebra.scheme_transform S₂ hv₂).mult
        (SchemeAlgebra.normalized_gap_ideal S₂ hv₂) := by
    intro _inst
    exact h_arg_6217.transform_ideal_condition_1 S₂ hv₂ h_loc_6974
  have h_loc_11868 : ideal_sheaves_over_field (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec
      [SchemeAlgebra.normalized_gap_ideal S₁ hv₁] := h_arg_6217.transform_boundary_condition S₁ hv₁ h_loc_1326
  have h_loc_11609 : ideal_sheaves_over_field (SchemeAlgebra.scheme_transform S₂ hv₂).structure_morphism_to_spec
      [SchemeAlgebra.normalized_gap_ideal S₂ hv₂] := h_arg_6217.transform_boundary_condition S₂ hv₂ h_loc_6974
  have h_ne_3 : ∀ D ∈ (SchemeAlgebra.scheme_transform S₁ hv₁).boundary, D ≠ ⊤ :=
    transformed_boundary_ne_top S₁ hv₁ h_le_8563
  have h_ne_142 : ∀ D ∈ (SchemeAlgebra.scheme_transform S₂ hv₂).boundary, D ≠ ⊤ :=
    transformed_boundary_ne_top S₂ hv₂ h_arg_580
  have h_loc_1748 : ((SchemeAlgebra.scheme_transform S₁ hv₁).pullback_scheme_data Q
      (π₁ ≫ (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec) π₁).theta_value_entry_nonvanishing :=
    combine_arithmetic_bounds.scheme_condition_of_normalized_gap (SchemeAlgebra.scheme_transform S₁ hv₁) h_loc_20618 Q
      (π₁ ≫ (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec) π₁ rfl
  have h_loc_11937 : (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).theta_value_entry_nonvanishing := by
    rw [splitting_height_transfer_pullback]
    exact htv _ h_loc_1748
  have h_loc_8934 : (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂).theta_value_entry_nonvanishing := by
    rw [h_loc_13528]
    exact h_loc_11937
  have h_le_8568 : (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂).dim ≤ S₂.dim := by
    rw [h_loc_13528]
    exact hdim
  have h_loc_8954 : ∀ x : ↥(pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).scheme,
      ideal_order_at (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).ideal x
        ≤ ((pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).mult : ℕ∞) :=
    fun x => SchemeModification.pullback_order_bound (SchemeAlgebra.scheme_transform S₁ hv₁) π₁ h_loc_20618 h_loc_23644 x
  have h_loc_3956 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).base
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).structure_morphism_to_spec
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).ideal
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).mult
        ((SchemeAlgebra.normalized_gap_ideal S₁ hv₁).comap π₁) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₁ ≫ (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec) := inst
    exact h_loc_5708 (SchemeAlgebra.scheme_transform S₁ hv₁).base
      (SchemeAlgebra.scheme_transform S₁ hv₁).scheme (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec
      Q π₁ (SchemeAlgebra.scheme_transform S₁ hv₁).ideal (SchemeAlgebra.scheme_transform S₁ hv₁).mult
      hm₁ (SchemeAlgebra.normalized_gap_ideal S₁ hv₁) h_loc_14520
  have h_loc_20649 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂).base
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂).structure_morphism_to_spec
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂).ideal
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂).mult
        ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₂ ≫ (SchemeAlgebra.scheme_transform S₂ hv₂).structure_morphism_to_spec) := inst
    exact h_loc_5708 (SchemeAlgebra.scheme_transform S₂ hv₂).base
      (SchemeAlgebra.scheme_transform S₂ hv₂).scheme (SchemeAlgebra.scheme_transform S₂ hv₂).structure_morphism_to_spec
      Q π₂ (SchemeAlgebra.scheme_transform S₂ hv₂).ideal (SchemeAlgebra.scheme_transform S₂ hv₂).mult
      hm₂ (SchemeAlgebra.normalized_gap_ideal S₂ hv₂) h_loc_16872
  have h_loc_950 : ideal_sheaves_over_field (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).structure_morphism_to_spec
      [(SchemeAlgebra.normalized_gap_ideal S₁ hv₁).comap π₁] :=
    singleton_boundary_comap (SchemeAlgebra.scheme_transform S₁ hv₁).structure_morphism_to_spec π₁
      (SchemeAlgebra.normalized_gap_ideal S₁ hv₁) h_loc_11868
  have h_loc_1674 : ideal_sheaves_over_field (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂).structure_morphism_to_spec
      [(SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂] :=
    singleton_boundary_comap (SchemeAlgebra.scheme_transform S₂ hv₂).structure_morphism_to_spec π₂
      (SchemeAlgebra.normalized_gap_ideal S₂ hv₂) h_loc_11609
  have hA : compatible_blowup_sequences π₁
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv S₂ (specialization_by_dimension A S₂)
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁)
        ((SchemeAlgebra.normalized_gap_ideal S₁ hv₁).comap π₁)).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeAlgebra.transformed_ideal_tower S₁ hv₁ hinv (specialization_by_dimension A S₁)).blowup_sequence_of_tower_with_centers :=
    h_loc_11417 h_arg_6217 combine_arithmetic_bounds h_le_66 h_loc_5708 hmono B hspec hshift S₁ S₂ hP₁ hP₂
      (SchemeAlgebra.scheme_transform S₁ hv₁) h_loc_20618 h_loc_23644 h_le_7377
      (SchemeAlgebra.normalized_gap_ideal S₁ hv₁) h_loc_14520 h_loc_11868 h_ne_3 π₁ h_loc_11937 hdim h_loc_3956 h_loc_950
  have hB : compatible_blowup_sequences π₂
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv S₂ (specialization_by_dimension A S₂)
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂)
        ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂)).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeAlgebra.transformed_ideal_tower S₂ hv₂ hinv (specialization_by_dimension A S₂)).blowup_sequence_of_tower_with_centers :=
    h_loc_11417 h_arg_6217 combine_arithmetic_bounds h_le_66 h_loc_5708 hmono B hspec hshift S₂ S₂ hP₂ hP₂
      (SchemeAlgebra.scheme_transform S₂ hv₂) h_loc_1549 h_loc_14993 h_le_3466
      (SchemeAlgebra.normalized_gap_ideal S₂ hv₂) h_loc_16872 h_loc_11609 h_ne_142 π₂ h_loc_8934 h_le_8568 h_loc_20649 h_loc_1674
  have hu : (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv S₂ (specialization_by_dimension A S₂)
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂)
        ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂)).boundary_tower_of_maximal.toBlowupSequence_1
      = (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv S₂ (specialization_by_dimension A S₂)
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁)
        ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂)).boundary_tower_of_maximal.toBlowupSequence_1 :=
    eq_of_heq (ideal_transport_heq hinv S₂ (specialization_by_dimension A S₂) h_loc_13528
      ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂)
      ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂) HEq.rfl)
  have h_loc_2489 : ideal_sheaves_over_field (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).structure_morphism_to_spec
      [(SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂] :=
    ideal_list_property_of_comparison h_loc_13528.symm
      [(SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂]
      [(SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂] HEq.rfl h_loc_1674
  have h_loc_17951 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).base
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).structure_morphism_to_spec
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).ideal
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁).mult
        ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂) := by
    intro inst
    have h_finite_74 : AlgebraicGeometry.LocallyOfFiniteType
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₂ hv₂) π₂).structure_morphism_to_spec := by
      rw [h_loc_13528]
      exact inst
    exact compare_ideals_over_field h_loc_13528.symm inst h_finite_74
      ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂)
      ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂) HEq.rfl (@h_loc_20649 h_finite_74)
  have hmid : (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv S₂ (specialization_by_dimension A S₂)
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁)
        ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂)).boundary_tower_of_maximal.toBlowupSequence_1.isomorphic_blowup_sequences
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv S₂ (specialization_by_dimension A S₂)
        (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁)
        ((SchemeAlgebra.normalized_gap_ideal S₁ hv₁).comap π₁)).boundary_tower_of_maximal.toBlowupSequence_1 :=
    boundary_base_change_of_shift hinv P hmono A B hspec hshift h_arg_6217
      combine_arithmetic_bounds h_le_66 h_loc_5708
      S₂ hP₂ (pullback_scheme_with_ideal_1 (SchemeAlgebra.scheme_transform S₁ hv₁) π₁) h_loc_11937 h_loc_8954 hdim
      ((SchemeAlgebra.normalized_gap_ideal S₂ hv₂).comap π₂)
      ((SchemeAlgebra.normalized_gap_ideal S₁ hv₁).comap π₁)
      h_loc_17951 h_loc_2489 h_loc_3956 h_loc_950
  have e₂ := compatible_blowup_sequences.option_equiv_marked_label h_loc_23247.compatible_blowup_step_1 hB
  have e₁ := compatible_blowup_sequences.option_equiv_marked_label hvv'.compatible_blowup_step_1 hA
  rw [hu] at e₂
  exact e₂.trans (hmid.trans e₁.symm)

theorem induction_rules_of_shift
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (hshift : IdealSheafShiftPrinciple P A)
    (h_arg_6217 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (h_le_66 : SchemeModification.tower_scheme_resolution_condition.{u})
    (h_loc_5708 : SchemeModification.boundary_resolution_condition_1.{u})
    (h_loc_11417 : ideal_locus_dimension_induction hinv P A) (h_mem_816 : dimension_specialization_condition hinv P A)
    (finite_place_sum_of_projective_image : ProperCenterCondition hinv P A) (h_le_3771 : tower_parameter_condition hinv P A)
    (hff : dimension_bound_condition.{u} P) (htv : normalized_gap_basis_transfer.{u}) (htm : proper_center_hypothesis.{u})
    (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hP : P T.dim)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    {Y : Scheme.{u}} (specialize_first_variable : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Flat h]
    (hq : h ≫ T.structure_morphism_to_spec = specialize_first_variable)
    (E' : List Y.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y specialize_first_variable h).boundary E')
    (hv' : ((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E').theta_value_entry_nonvanishing)
    (hP' : P ((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E').dim)
    (h_loc_23073 : (SchemeGeometry_1.cubic_splitting_height_transfer T).theta_value_entry_nonvanishing)
    (h_loc_20292 : (pullback_with_boundary T specialize_first_variable h E').theta_value_entry_nonvanishing)
    (hqc : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.snd (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) ≫
        (SchemeAlgebra.scheme_transform (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073).structure_morphism_to_spec))
    (h_loc_8842 : scheme_complexity
        (Limits.pullback (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 ≫ h)
          (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)) ≤
      (T.pullback_scheme_data Y specialize_first_variable h).dim) :
    compatible_blowup_sequences h
      (combine_ideal_sheaf_loci hinv A ((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E')).toBlowupSequence_1
      (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1 := by
  have horder : iterated_coefficient_ideal_order_locus.{u} :=
    h_arg_6217.scheme_condition_13.scheme_resolution_condition_holds
  have h_loc_3438 : ∀ x : ↥((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E').scheme,
      ideal_order_at ((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E').ideal x
        ≤ ((((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E').mult : ℕ) : ℕ∞) :=
    fun x => SchemeModification.pullback_order_bound T h wed_100 h_loc_11950 x
  by_cases h_arg_6151 : order_at_least_locus (T.ideal.comap h) T.mult = (∅ : Set ↥Y)
  · have h_loc_6747 :
        (combine_ideal_sheaf_loci hinv A ((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E')).toBlowupSequence_1.length = 0 :=
      combined_length_zero hinv P A _ hv' hP' h_loc_3438 h_arg_6151
    by_cases h_arg_207 : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)
    · exact compatible_of_lengths_zero h _ _ h_loc_6747
        (combined_length_zero hinv P A T wed_100 hP h_loc_11950 h_arg_207)
    · exact h_mem_816 T ⟨hP, h_loc_11950, Set.nonempty_iff_ne_empty.mpr h_arg_207, wed_100⟩ h _ h_loc_6747 h_arg_6151
  · have h_loc_23539 : (order_at_least_locus (T.ideal.comap h) T.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr h_arg_6151
    have h_loc_19652 : (order_at_least_locus T.ideal T.mult).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro house_zero_2
      exact h_arg_6151 (empty_order_locus_comap T wed_100 h house_zero_2)
    have h_loc_21461 : CubicSplittingHeightData P T := ⟨hP, h_loc_11950, h_loc_19652, wed_100⟩
    have h_loc_3013 : CubicSplittingHeightData P ((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E') := ⟨hP', h_loc_3438, h_loc_23539, hv'⟩
    obtain ⟨d₁, hd₁, he₁⟩ := exists_tower_of_reduction finite_place_sum_of_projective_image h_le_3771 htv htm T h_loc_21461
    obtain ⟨d₂, hd₂, he₂⟩ := exists_tower_of_reduction finite_place_sum_of_projective_image h_le_3771 htv htm
      ((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E') h_loc_3013
    have h_loc_11450 : SchemeGeometry_1.cubic_splitting_height_transfer ((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E')
        = pullback_with_boundary T specialize_first_variable h E' :=
      (transfer_eq_with_boundary ((T.pullback_scheme_data Y specialize_first_variable h).with_boundary E')).trans rfl
    have h_loc_10497 : CubicSplittingHeightData P (SchemeGeometry_1.cubic_splitting_height_transfer T) := h_loc_21461.cubic_splitting_height_transfer_1 htv
    have h_loc_5013 : CubicSplittingHeightData P (pullback_with_boundary T specialize_first_variable h E') :=
      splitting_height_data_congr h_loc_11450 (h_loc_3013.cubic_splitting_height_transfer_1 htv)
    have h_loc_2245 : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)
        (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 hinv
          (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))).blowup_sequence_of_tower_with_centers d₁.blowup_sequence_of_tower_with_centers := hd₁
    have h_loc_24436 : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292)
        (SchemeAlgebra.transformed_ideal_tower (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 hinv
          (specialization_by_dimension A (pullback_with_boundary T specialize_first_variable h E'))).blowup_sequence_of_tower_with_centers d₂.blowup_sequence_of_tower_with_centers :=
      compatible_normalized_scheme_data hinv A h_loc_11450 ((h_loc_3013.cubic_splitting_height_transfer_1 htv).valid) h_loc_20292 d₂ d₂
        HEq.rfl hd₂
    have h_loc_3466 : AlgebraicGeometry.Flat
        (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) :=
      (hff (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_10497).2
    have h_surj_20 : AlgebraicGeometry.Surjective
        (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) :=
      (hff (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_10497).1
    have h_loc_51 : AlgebraicGeometry.Flat
        (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292) :=
      (hff (pullback_with_boundary T specialize_first_variable h E') h_loc_5013).2
    have h_surj : AlgebraicGeometry.Surjective
        (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292) :=
      (hff (pullback_with_boundary T specialize_first_variable h E') h_loc_5013).1
    have h_loc_23095 : ∀ i, i < (SchemeAlgebra.transformed_ideal_tower (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 hinv
          (specialization_by_dimension A (pullback_with_boundary T specialize_first_variable h E'))).blowup_sequence_of_tower_with_centers.length →
        (SchemeAlgebra.transformed_ideal_tower (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 hinv
          (specialization_by_dimension A (pullback_with_boundary T specialize_first_variable h E'))).blowup_sequence_of_tower_with_centers.center i ≠ ⊤ :=
      fun i hi => finite_place_sum_of_projective_image.finite_type_scheme_reduction (pullback_with_boundary T specialize_first_variable h E') h_loc_5013 i hi
    have h_loc_15671 : AlgebraicGeometry.Smooth
        (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073) :=
      SchemeAlgebra.normalized_projection_smooth _ h_loc_23073
    have h_loc_13905 : AlgebraicGeometry.Smooth
        (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292) :=
      SchemeAlgebra.normalized_projection_smooth _ h_loc_20292
    have h_loc_5503 := @smooth_surjective_comparison T.scheme Y h ‹AlgebraicGeometry.Smooth h› _ _
      (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)
      (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292)
      h_loc_15671 h_loc_13905 h_surj_20
    have h_loc_18394 : ∀ D ∈ (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary, D ≠ ⊤ :=
      boundary_ne_top_of_eq (transfer_eq_with_boundary T).symm
        (fun D hD => transformed_list_ne_top T.boundary D hD)
    have h_ne_162 : ∀ D ∈ (pullback_with_boundary T specialize_first_variable h E').boundary, D ≠ ⊤ :=
      fun D hD => transformed_list_ne_top E' D hD
    have h_loc_8096 : NonemptyOrderLocus (SchemeGeometry_1.cubic_splitting_height_transfer T).ideal (SchemeGeometry_1.cubic_splitting_height_transfer T).mult :=
      ⟨h_loc_10497.smooth_ideal_reduction, h_loc_10497.order_locus_nonempty⟩
    have h_mem_2549 : NonemptyOrderLocus (pullback_with_boundary T specialize_first_variable h E').ideal
        (pullback_with_boundary T specialize_first_variable h E').mult :=
      ⟨h_loc_5013.smooth_ideal_reduction, h_loc_5013.order_locus_nonempty⟩
    have h_loc_23644 := transform_order_bound_1 h_arg_6217 horder (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 h_loc_11950 h_loc_8096
    have h_loc_14993 := transform_order_bound_1 h_arg_6217 horder (pullback_with_boundary T specialize_first_variable h E') h_loc_20292
      h_loc_3438 h_mem_2549
    have h_loc_13528 := @boundary_relation_base_change T Y specialize_first_variable h ‹AlgebraicGeometry.Smooth h› hq E' hE
      h_loc_23073 h_loc_20292 h_surj h_loc_5503.2.2
    rw [he₁, he₂]
    refine flat_surjective_comparison h
      (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073)
      (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292)
      h_loc_3466 h_surj_20 h_loc_51 h_surj
      (SchemeAlgebra.transformed_ideal_tower (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073 hinv
        (specialization_by_dimension A (SchemeGeometry_1.cubic_splitting_height_transfer T))).blowup_sequence_of_tower_with_centers
      (SchemeAlgebra.transformed_ideal_tower (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 hinv
        (specialization_by_dimension A (pullback_with_boundary T specialize_first_variable h E'))).blowup_sequence_of_tower_with_centers
      d₁.blowup_sequence_of_tower_with_centers d₂.blowup_sequence_of_tower_with_centers h_loc_2245 h_loc_24436 h_loc_23095 ?_
    intro v v' h_loc_23247 hvv'
    exact boundary_shift_compatibility hinv P hmono A B hspec hshift h_arg_6217 combine_arithmetic_bounds h_le_66 h_loc_5708 h_loc_11417 htv
      (SchemeGeometry_1.cubic_splitting_height_transfer T) (pullback_with_boundary T specialize_first_variable h E') h_loc_23073 h_loc_20292 hP hP'
      h_loc_11950 h_loc_3438 h_loc_10497.order_locus_nonempty h_loc_5013.order_locus_nonempty h_loc_18394 h_ne_162
      h_surj_20 h_surj h_loc_23644 h_loc_14993
      (Limits.pullback.snd (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 ≫ h)
        (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
      (Limits.pullback.fst (SchemeAlgebra.normalized_scheme_projection (pullback_with_boundary T specialize_first_variable h E') h_loc_20292 ≫ h)
        (SchemeAlgebra.normalized_scheme_projection (SchemeGeometry_1.cubic_splitting_height_transfer T) h_loc_23073))
      h_loc_5503.2.1 h_loc_5503.1 h_loc_13528 hqc h_loc_8842 v v' h_loc_23247 hvv'

end SchemeConstructions_1

end SchemeGeometry_7

end
