import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.FieldExtensionPullbackCondition_M03579
import R.BoundaryIdealFactorization_M28420
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.IsBoundaryCompatibleGapBasis_M63390
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure RelativeSchemeDiagram (T : SchemeOverField.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) where
  underlying_scheme_1 : Scheme.{u}
  ambient_scheme : Scheme.{u}
  constant_arity_term : underlying_scheme_1 ⟶ T.scheme
  structure_morphism_to_spec : underlying_scheme_1 ⟶ Spec (CommRingCat.of T.base)
  ideal : underlying_scheme_1.IdealSheafData
  mult : ℕ
  boundary : List underlying_scheme_1.IdealSheafData
  left : ambient_scheme ⟶ underlying_scheme_1
  top : ambient_scheme ⟶ Y
  comp_structure_morphism_1 : constant_arity_term ≫ T.structure_morphism_to_spec = structure_morphism_to_spec
  dim_le : scheme_complexity underlying_scheme_1 ≤ T.dim
  isPullback : IsPullback left top constant_arity_term g
  valid : (SchemeOverField.mk T.base underlying_scheme_1 structure_morphism_to_spec ideal mult boundary).theta_value_entry_nonvanishing

namespace RelativeSchemeDiagram

variable {T : SchemeOverField.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

abbrev exists_fixed_sl_triple (S : RelativeSchemeDiagram T g) : SchemeOverField.{u} :=
  SchemeOverField.mk T.base S.underlying_scheme_1 S.structure_morphism_to_spec S.ideal S.mult S.boundary

abbrev scheme_with_boundary (S : RelativeSchemeDiagram T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (E : List S.ambient_scheme.IdealSheafData) :
    SchemeOverField.{u} :=
  (S.exists_fixed_sl_triple.pullback_scheme_with_ideal_over_field S.ambient_scheme k' (S.top ≫ q) S.left).with_boundary E

theorem order_comap_left (S : RelativeSchemeDiagram T g) (hT : T.theta_value_entry_nonvanishing)
    (hg : compatible_scheme_morphism T g) (A : S.underlying_scheme_1.IdealSheafData) (y : ↥S.ambient_scheme) :
    ideal_order_at (A.comap S.left) y = ideal_order_at A (S.left.base y) := by
  have com_102 :
      (SchemeOverField.mk T.base S.underlying_scheme_1 S.structure_morphism_to_spec S.ideal T.mult S.boundary).theta_value_entry_nonvanishing :=
    { charZero := S.valid.charZero
      membership_eq := S.valid.membership_eq
      sheaf_membership_identity := S.valid.sheaf_membership_identity
      one_le_mult := hT.one_le_mult
      quasi_compact := S.valid.quasi_compact
      smooth := S.valid.smooth
      scheme_compatibility := S.valid.scheme_compatibility }
  exact hg S.underlying_scheme_1 S.constant_arity_term S.structure_morphism_to_spec S.ideal S.boundary com_102 S.comp_structure_morphism_1
    S.ambient_scheme S.left S.top S.isPullback A y

theorem order_comap_le (S : RelativeSchemeDiagram T g) (hT : T.theta_value_entry_nonvanishing)
    (hg : compatible_scheme_morphism T g) (A : S.underlying_scheme_1.IdealSheafData) (c : ℕ∞)
    (hA : ∀ x : ↥S.underlying_scheme_1, ideal_order_at A x ≤ c) (y : ↥S.ambient_scheme) :
    ideal_order_at (A.comap S.left) y ≤ c := by
  rw [S.order_comap_left hT hg A y]
  exact hA (S.left.base y)

theorem flat_left (S : RelativeSchemeDiagram T g) [AlgebraicGeometry.Flat g] :
    AlgebraicGeometry.Flat S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) S.isPullback.flip ‹AlgebraicGeometry.Flat g›

end RelativeSchemeDiagram

def relative_base_change_condition (T : SchemeOverField.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : RelativeSchemeDiagram T g) (E : List S.ambient_scheme.IdealSheafData),
    SchemeOverField.boundary_list_relation (List.map (fun D => D.comap S.left) S.boundary) E →
    (S.scheme_with_boundary k' q E).theta_value_entry_nonvanishing →
      boundary_adjusted_ideal E (S.ideal.comap S.left)
        = (boundary_adjusted_ideal S.boundary S.ideal).comap S.left

def parameter_pullback_condition (F : scheme_parameter_type.{u}) (n : ℕ) (T : SchemeOverField.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : RelativeSchemeDiagram T g),
    (∀ x : ↥S.underlying_scheme_1, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞)) →
    ∀ (E : List S.ambient_scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (List.map (fun D => D.comap S.left) S.boundary) E →
      (S.scheme_with_boundary k' q E).theta_value_entry_nonvanishing →
      scheme_complexity S.ambient_scheme ≤ n →
        compatible_blowup_sequences S.left (F (S.scheme_with_boundary k' q E)).toBlowupSequence_1 (F S.exists_fixed_sl_triple).toBlowupSequence_1

def locus_invariance_condition (τ : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : RelativeSchemeDiagram T g),
    BlowupSequence.IsBoundaryCompatibleGapBasis S.exists_fixed_sl_triple →
    ∀ (E : List S.ambient_scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (List.map (fun D => D.comap S.left) S.boundary) E →
      BlowupSequence.IsBoundaryCompatibleGapBasis (S.scheme_with_boundary k' q E) →
        compatible_blowup_sequences S.left
          (invariant_ideal_sheaf_locus τ (S.scheme_with_boundary k' q E)).toBlowupSequence_1
          (invariant_ideal_sheaf_locus τ S.exists_fixed_sl_triple).toBlowupSequence_1

structure FlatSchemeRule (τ : IdealSheafLocusInvariance.{u}) (F : scheme_parameter_type.{u}) (n : ℕ)
    (T : SchemeOverField.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) : Prop where
  rule : parameter_pullback_condition F n T g k' q
  flat : AlgebraicGeometry.Flat g
  parameter_ideal_condition : locus_invariance_condition τ T g k' q
  scheme_ideal_condition_4 : relative_base_change_condition T g k' q
  order : compatible_scheme_morphism T g

end SchemeGeometry_7

end
