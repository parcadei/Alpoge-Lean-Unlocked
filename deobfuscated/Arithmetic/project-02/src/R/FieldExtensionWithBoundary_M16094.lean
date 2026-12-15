import Mathlib
import R.MemOrderAtLeastLocus_M29553
import R.BlowupSequencePullbackCompatibility_M16510
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsIndependentLinearProjections_M37445
import R.BoundaryIntersectionBounds_M42939
import R.IsBoundaryCompatibleGapBasis_M63390
import R.ExistsBoundAfterMatrixMap_M81686
import R.BoundaryGapInduction_M04086
import R.FlatTerminalTowerMap_M91048
import R.EventuallySiegelFamilyEstimate_M85715
import R.SmoothPushforward_M01475
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry_7

def flat_specialization_principle : Prop :=
  ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structure_morphism_to_spec = pB →
      ∀ (rational_matrix_size_bound : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemeOverField.mk T.base T.instField B pB rational_matrix_size_bound T.mult EB).theta_value_entry_nonvanishing →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)),
          IsPullback a b' b (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) →
          ∀ (A : B.IdealSheafData) (y : ↥Q), ideal_order_at (A.comap a) y = ideal_order_at A (a y)

instance surjective_field_base_change (k L : Type u) [Field k] [Field L]
    (f : k →+* L) (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    AlgebraicGeometry.Surjective (pullback.fst p (spec_map_of_field_hom k L f)) :=
  inferInstance

private theorem field_extension_with_boundary (h_arg_190 : BoundaryIntersectionBounds.{u})
    (hinv : IdealSheafLocusInvariance.{u})
    (h_loc_11950 : flat_specialization_principle.{u}) (T : SchemeOverField.{u})
    (hT : BlowupSequence.IsBoundaryCompatibleGapBasis T) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData)
    (hE : SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E')
    (hT' : BlowupSequence.IsBoundaryCompatibleGapBasis ((T.stable_under_base_changed_endomorphism L f).with_boundary E')) :
    compatible_blowup_sequences (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
      (invariant_ideal_sheaf_locus hinv ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1
      (invariant_ideal_sheaf_locus hinv T).toBlowupSequence_1 := by
  have : AlgebraicGeometry.Flat (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) :=
    inferInstance
  have h_loc_24133 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structure_morphism_to_spec = pB →
      ∀ (rational_matrix_size_bound : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@SchemeOverField.mk T.base T.instField B pB rational_matrix_size_bound T.mult EB).theta_value_entry_nonvanishing →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)),
          IsPullback a b' b (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_order_at (A.comap a) z = ideal_order_at A (a z) :=
    h_loc_11950 T hT.valid L f
  exact flat_pullback_ideal_condition h_arg_190 hinv T
    (pullback T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) L
    (pullback.snd T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
    (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f)) E' hT hE.symm hT' h_loc_24133

theorem centers_in_boundary_by_dimension
    (h_arg_190 : BoundaryIntersectionBounds.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (h_loc_11950 : flat_specialization_principle.{u}) (P : ℕ → Prop) :
    BlowupSequence.CentersInBoundaryByDimension P (invariant_ideal_sheaf_locus hinv) := by
  have h_loc_3526 := invariant_locus_centers_in_boundary h_arg_190 hinv
  have eva_108 : ∀ T : SchemeOverField.{u}, BlowupSequence.IsBoundaryCompatibleGapBasis T →
      ∀ i : ℕ, i < (invariant_ideal_sheaf_locus hinv T).length →
        (invariant_ideal_sheaf_locus hinv T).center i ≠ ⊤ := fun T hT i hi =>
    (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
      (boundary_compatible_center_support h_arg_190 hinv T hT i hi)
  refine
    { center_support_subset_1 := fun T hT _ => h_loc_3526.center_support_subset_1 T hT
      cert := fun T hT _ => h_loc_3526.cert T hT
      base_change := ?_
      char_zero_scheme_condition_3 := ?_
      center_eq := fun T hT _ => h_loc_3526.center_eq T hT
      boundary_invariant_ne_zero := fun T hT _ => h_loc_3526.boundary_invariant_ne_zero T hT
      scaled_sq_mul_pow_le_two_pow_size := fun T hT _ => h_loc_3526.scaled_sq_mul_pow_le_two_pow_size T hT
      order_locus_condition := fun T hT _ => h_loc_3526.order_locus_condition T hT
      center_nonempty := fun T hT _ => h_loc_3526.center_nonempty T hT
      smooth_scheme_of_char_zero := fun T hT _ => h_loc_3526.smooth_scheme_of_char_zero T hT
      char_zero_scheme_condition_2 := ?_
      char_zero_scheme_condition := ?_
      scheme_with_ideal_condition_1 := fun T hT _ => h_loc_3526.scheme_with_ideal_condition_1 T hT }
  · intro T hT _ L instL h_arg_8986 f E' hE hT' _
    exact field_extension_with_boundary h_arg_190 hinv h_loc_11950 T hT L f E' hE hT'
  · intro T hT _ L instL h_arg_8986 f E' hE hT' _
    exact (field_extension_with_boundary h_arg_190 hinv h_loc_11950 T hT L f E' hE
      hT').scheme_data_compatible_of_proper_centers (eva_108 T hT)
  · intro T hT _ Y q h h_arg_5610 hq E' hE hT' _
    exact smooth_pullback_ideal_condition h_arg_190 hinv T hT Y q h hq E' hE hT'
  · intro T hT _ Y q h h_arg_5610 h_arg_9248 hq E' hE hT' _
    exact (smooth_pullback_ideal_condition h_arg_190 hinv T hT Y q h hq E' hE
      hT').scheme_data_compatible_of_proper_centers (eva_108 T hT)

end SchemeGeometry_7
