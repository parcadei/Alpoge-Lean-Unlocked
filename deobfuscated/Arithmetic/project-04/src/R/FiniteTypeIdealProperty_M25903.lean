import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.ChartConditionIffExistsCoordinates_M86516
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.SmoothPushforward_M01475
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def scheme_with_ideal (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : SchemeOverField.{u} :=
  SchemeOverField.mk k X p I 1 E

@[simp] theorem scheme_with_ideal_base (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (scheme_with_ideal k X p I E).base = k := rfl

@[simp] theorem scheme_with_ideal_scheme (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (scheme_with_ideal k X p I E).scheme = X := rfl

@[simp] theorem scheme_with_ideal_structure (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (scheme_with_ideal k X p I E).structure_morphism_to_spec = p := rfl

@[simp] theorem scheme_with_ideal_ideal (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (scheme_with_ideal k X p I E).ideal = I := rfl

@[simp] theorem scheme_with_ideal_mult (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (scheme_with_ideal k X p I E).mult = 1 := rfl

@[simp] theorem scheme_with_ideal_boundary (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (scheme_with_ideal k X p I E).boundary = E := rfl

@[simp] theorem scheme_with_ideal_dim (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (scheme_with_ideal k X p I E).dim = scheme_complexity X := rfl

theorem scheme_with_ideal_pullback (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X) :
    (scheme_with_ideal k X p I E).pullback_scheme_data Y q h
      = scheme_with_ideal k Y q (I.comap h) (E.map fun D => D.comap h) := rfl

theorem finite_type_ideal_property (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) :
    (scheme_with_ideal k X p I E).theta_value_entry_nonvanishing where
  charZero := inferInstanceAs (CharZero k)
  membership_eq := inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p)
  sheaf_membership_identity := hI
  one_le_mult := le_refl 1
  quasi_compact := inferInstanceAs (AlgebraicGeometry.QuasiCompact p)
  smooth := inferInstanceAs (AlgebraicGeometry.Smooth p)
  scheme_compatibility := hE

def blowup_sequence_condition_1 : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (J : X.IdealSheafData),
    (↑Z.support : Set ↥X) ⊆ (↑J.support : Set ↥X) → J ≤ Z

namespace SpecializationInduction

def unit_order_boundary_sequence (B : SpecializationInduction.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : IdealBoundarySequence p I 1 E :=
  (B.scheme_data_at (scheme_complexity X)).scheme_condition_12 (scheme_with_ideal k X p I E)

theorem scheme_condition_at_complexity (B : SpecializationInduction.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    B.unit_order_boundary_sequence k X p I E
      = (B.scheme_data_at (scheme_complexity X)).scheme_condition_12 (scheme_with_ideal k X p I E) := rfl

end SpecializationInduction

def specialization_induction_condition (B : SpecializationInduction.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (j : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion j],
    j ≫ p' = p →
    ∀ (c : ℕ), 1 ≤ c → relative_morphism_condition p' j c →
    ∀ (I : X.IdealSheafData), is_admissible_center I →
      is_admissible_center (ideal_sheaf_image_1 j I) →
      ideal_sheaves_over_field p ([] : List X.IdealSheafData) →
      ideal_sheaves_over_field p' ([] : List X'.IdealSheafData) →
      blowup_sequences_compatible j (B.unit_order_boundary_sequence k X p I []).toBlowupSequence_1
        (B.unit_order_boundary_sequence k X' p' (ideal_sheaf_image_1 j I) []).toBlowupSequence_1

namespace SpecializationInduction

private theorem unit_order_tower_eq_bounded_tower (B : SpecializationInduction.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) {N : ℕ} (h : scheme_complexity X ≤ N) :
    (B.unit_order_boundary_sequence k X p I E).toBlowupSequence_1
      = ((B.scheme_data_at N).scheme_condition_12 (scheme_with_ideal k X p I E)).toBlowupSequence_1 := by
  have hs : (B.scheme_data_at (scheme_complexity X)).scheme_condition_12 (scheme_with_ideal k X p I E)
      = (B.scheme_data_at N).scheme_condition_12 (scheme_with_ideal k X p I E) :=
    (B.scheme_condition_stable_1 h (scheme_with_ideal k X p I E)
      (le_of_eq (scheme_with_ideal_dim k X p I E))).symm
  exact congrArg (fun s : (scheme_with_ideal k X p I E).UltrafilterSpecialization => s.toBlowupSequence_1) hs

theorem finite_type_scheme_bound (B : SpecializationInduction.{u}) (h_loc_1568 : blowup_sequence_condition_1.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (_hI : is_admissible_center I)
    (E : List X.IdealSheafData) (h_arg_11938 : ideal_sheaves_over_field p E) :
    boundary_sequence_admissible (B.unit_order_boundary_sequence k X p I E) := by
  intro i hi J blo_104
  have eval2_smul_of_is_homogeneous : AlgebraicGeometry.Smooth
      (((B.unit_order_boundary_sequence k X p I E).center i).subschemeι ≫ (B.unit_order_boundary_sequence k X p I E).boundary_structure_morphism i) := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact (B.unit_order_boundary_sequence k X p I E).smooth_boundary_strata i hi
  exact h_loc_1568 k ((B.unit_order_boundary_sequence k X p I E).extend_by_product i) ((B.unit_order_boundary_sequence k X p I E).boundary_structure_morphism i)
    ((B.unit_order_boundary_sequence k X p I E).center i) J blo_104

def specialization_sequence (B : SpecializationInduction.{u}) (h_loc_1568 : blowup_sequence_condition_1.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) : MarkedBlowupSequence p I E :=
  (B.unit_order_boundary_sequence k X p I E).boundary_tower_of_maximal (B.finite_type_scheme_bound h_loc_1568 k X p I hI E hE)

def scheme_data_of_specialization (B : SpecializationInduction.{u}) (h_loc_1568 : blowup_sequence_condition_1.{u}) :
    scheme_data_type.{u} :=
  fun k integrable_fderiv_smul h_arg_7360 X p ism exists_local_implicit_solution h_arg_6174 I hI E hE =>
    @specialization_sequence B h_loc_1568 k integrable_fderiv_smul h_arg_7360 X p ism exists_local_implicit_solution h_arg_6174 I hI E hE

theorem smooth_scheme_resolution (B : SpecializationInduction.{u}) (h_loc_1568 : blowup_sequence_condition_1.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) :
    (B.scheme_data_of_specialization h_loc_1568 k X p I hI E hE).toBlowupSequence_1
      = (B.unit_order_boundary_sequence k X p I E).toBlowupSequence_1 :=
  IdealBoundarySequence.maximal_boundary_tower (B.unit_order_boundary_sequence k X p I E)
    (B.finite_type_scheme_bound h_loc_1568 k X p I hI E hE)

theorem specialization_sequence_spec (B : SpecializationInduction.{u}) (h_loc_1568 : blowup_sequence_condition_1.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) :
    (B.scheme_data_of_specialization h_loc_1568 k X p I hI E hE).boundary_product_ideal
      = (B.unit_order_boundary_sequence k X p I E).boundary_product_ideal :=
  IdealBoundarySequence.maximal_boundary_tower_data (B.unit_order_boundary_sequence k X p I E)
    (B.finite_type_scheme_bound h_loc_1568 k X p I hI E hE)

private theorem scheme_induction_center (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (hφ : φ ≫ p = p')
    (hI' : is_admissible_center (I.comap φ))
    (hle_121 : ideal_sheaves_over_field p' (E.map fun D => D.comap φ)) :
    compatible_blowup_sequences φ
      (B.unit_order_boundary_sequence k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toBlowupSequence_1
      (B.unit_order_boundary_sequence k X p I E).toBlowupSequence_1 := by
  have hV := finite_type_ideal_property k X p I hI E hE
  have hV' := finite_type_ideal_property k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hle_121
  have h_loc_19477 : (scheme_with_ideal k X p I E).dim ≤ max (scheme_complexity X) (scheme_complexity X') :=
    le_max_left _ _
  have h_loc_19448 : (scheme_with_ideal k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (scheme_complexity X) (scheme_complexity X') := le_max_right _ _
  rw [B.unit_order_tower_eq_bounded_tower k X p I E (le_max_left (scheme_complexity X) (scheme_complexity X')),
    B.unit_order_tower_eq_bounded_tower k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (scheme_complexity X) (scheme_complexity X'))]
  exact @MarkedReductionCertificate.marked_reduction_smooth_pullback
    (fun d => d ≤ max (scheme_complexity X) (scheme_complexity X'))
    ((B.scheme_data_at (max (scheme_complexity X) (scheme_complexity X'))).scheme_condition_12)
    ((B.scheme_data_at (max (scheme_complexity X) (scheme_complexity X'))).scheme_with_ideal_condition)
    (B.specialization_condition_at hB (max (scheme_complexity X) (scheme_complexity X')))
    (scheme_with_ideal k X p I E) hV h_loc_19477 X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ)) hφ hV' h_loc_19448

private theorem scheme_induction_transform (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
    (hφ : φ ≫ p = p')
    (hI' : is_admissible_center (I.comap φ))
    (hle_121 : ideal_sheaves_over_field p' (E.map fun D => D.comap φ)) :
    scheme_data_compatible φ
      (B.unit_order_boundary_sequence k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toBlowupSequence_1
      (B.unit_order_boundary_sequence k X p I E).toBlowupSequence_1 := by
  have hV := finite_type_ideal_property k X p I hI E hE
  have hV' := finite_type_ideal_property k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) hle_121
  have h_loc_19477 : (scheme_with_ideal k X p I E).dim ≤ max (scheme_complexity X) (scheme_complexity X') :=
    le_max_left _ _
  have h_loc_19448 : (scheme_with_ideal k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (scheme_complexity X) (scheme_complexity X') := le_max_right _ _
  rw [B.unit_order_tower_eq_bounded_tower k X p I E (le_max_left (scheme_complexity X) (scheme_complexity X')),
    B.unit_order_tower_eq_bounded_tower k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (scheme_complexity X) (scheme_complexity X'))]
  exact @MarkedReductionCertificate.smooth_pullback_dimension_property
    (fun d => d ≤ max (scheme_complexity X) (scheme_complexity X'))
    ((B.scheme_data_at (max (scheme_complexity X) (scheme_complexity X'))).scheme_condition_12)
    ((B.scheme_data_at (max (scheme_complexity X) (scheme_complexity X'))).scheme_with_ideal_condition)
    (B.specialization_condition_at hB (max (scheme_complexity X) (scheme_complexity X')))
    (scheme_with_ideal k X p I E) hV h_loc_19477 X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ))
    (inferInstanceAs (AlgebraicGeometry.Surjective φ)) hφ hV' h_loc_19448

private theorem scheme_induction_boundary (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    (hI' : is_admissible_center
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))))
    (hle_121 : ideal_sheaves_over_field (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))) :
    compatible_blowup_sequences (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))
      (B.unit_order_boundary_sequence K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
        (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))).toBlowupSequence_1
      (B.unit_order_boundary_sequence k X p I E).toBlowupSequence_1 := by
  have hV := finite_type_ideal_property k X p I hI E hE
  have hV' := finite_type_ideal_property K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
    (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hle_121
  have h_loc_19477 : (scheme_with_ideal k X p I E).dim
      ≤ max (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))) :=
    le_max_left _ _
  have h_loc_19448 : (scheme_with_ideal K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))).dim
      ≤ max (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))) :=
    le_max_right _ _
  rw [B.unit_order_tower_eq_bounded_tower k X p I E
      (le_max_left (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f)))),
    B.unit_order_tower_eq_bounded_tower K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (le_max_right (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))))]
  exact (B.specialization_condition_at hB
      (max (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))))).base_change_dimension_property
    (scheme_with_ideal k X p I E) hV h_loc_19477 K f hV' h_loc_19448

private theorem scheme_induction_resolution (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))]
    (hI' : is_admissible_center
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))))
    (hle_121 : ideal_sheaves_over_field (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))) :
    scheme_data_compatible (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))
      (B.unit_order_boundary_sequence K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
        (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))).toBlowupSequence_1
      (B.unit_order_boundary_sequence k X p I E).toBlowupSequence_1 := by
  have hV := finite_type_ideal_property k X p I hI E hE
  have hV' := finite_type_ideal_property K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
    (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hle_121
  have h_loc_19477 : (scheme_with_ideal k X p I E).dim
      ≤ max (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))) :=
    le_max_left _ _
  have h_loc_19448 : (scheme_with_ideal K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))).dim
      ≤ max (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))) :=
    le_max_right _ _
  rw [B.unit_order_tower_eq_bounded_tower k X p I E
      (le_max_left (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f)))),
    B.unit_order_tower_eq_bounded_tower K (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
      (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f)))
      (le_max_right (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))))]
  exact (B.specialization_condition_at hB
      (max (scheme_complexity X)
        (scheme_complexity (CategoryTheory.Limits.pullback p
          (spec_map_of_field_hom k K f))))).normalized_basis_field_extension
    (scheme_with_ideal k X p I E) hV h_loc_19477 K f hV' h_loc_19448

private theorem scheme_induction_compatibility (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : is_admissible_center I)
    (E : List X.IdealSheafData) (hE : ideal_sheaves_over_field p E) :
    (B.unit_order_boundary_sequence k X p I E).boundary_product_ideal = ⊤ := by
  have hV := finite_type_ideal_property k X p I hI E hE
  have hP : (scheme_with_ideal k X p I E).dim ≤ scheme_complexity X := le_refl _
  have hres : IdealBoundarySequence.boundary_sequence_admissible_1 (B.unit_order_boundary_sequence k X p I E) :=
    (B.specialization_condition_at hB (scheme_complexity X)).smooth_scheme_of_char_zero (scheme_with_ideal k X p I E) hV hP
  have h1 : SchemeGeometry_7.order_at_least_locus (B.unit_order_boundary_sequence k X p I E).boundary_product_ideal 1 = ∅ :=
    (IdealBoundarySequence.terminal_iff_order_locus_empty (B.unit_order_boundary_sequence k X p I E)).mp hres
  apply (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr
  apply Set.eq_empty_of_subset_empty
  intro x hx
  have hx' : x ∈ SchemeGeometry_7.order_at_least_locus (B.unit_order_boundary_sequence k X p I E).boundary_product_ideal 1 :=
    (order_one_locus_iff_support (B.unit_order_boundary_sequence k X p I E).boundary_product_ideal x).mpr hx
  rw [h1] at hx'
  exact hx'

theorem smooth_pushforward_of_induction (B : SpecializationInduction.{u}) (hB : B.SchemeInductionHypotheses)
    (h_loc_1568 : blowup_sequence_condition_1.{u}) (h_loc_6245 : specialization_induction_condition.{u} B) :
    SmoothPushforward (B.scheme_data_of_specialization h_loc_1568) where
  pushforward := by
    intro k _ _ S X pS p _ _ _ _ _ _ j _ h_le_639 c hc hcc I hI hIX h_mem_1776 h_loc_16937
    rw [B.smooth_scheme_resolution h_loc_1568 k S pS I hI [] h_mem_1776,
      B.smooth_scheme_resolution h_loc_1568 k X p (ideal_sheaf_image_1 j I) hIX [] h_loc_16937]
    exact h_loc_6245 k S X pS p j h_le_639 c hc hcc I hI hIX h_mem_1776 h_loc_16937
  base_change := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' hle_121
    rw [B.smooth_scheme_resolution h_loc_1568 K
        (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
        (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hle_121,
      B.smooth_scheme_resolution h_loc_1568 k X p I hI E hE]
    exact B.scheme_induction_boundary hB k X p I hI E hE K f hI' hle_121
  char_zero_scheme_condition_3 := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' hle_121
    rw [B.smooth_scheme_resolution h_loc_1568 K
        (CategoryTheory.Limits.pullback p (spec_map_of_field_hom k K f))
        (CategoryTheory.Limits.pullback.snd p (spec_map_of_field_hom k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (spec_map_of_field_hom k K f))) hle_121,
      B.smooth_scheme_resolution h_loc_1568 k X p I hI E hE]
    exact B.scheme_induction_resolution hB k X p I hI E hE K f hI' hle_121
  final_ideal_eq_top := by
    intro k _ _ X p _ _ _ I hI E hE
    rw [B.specialization_sequence_spec h_loc_1568 k X p I hI E hE]
    exact B.scheme_induction_compatibility hB k X p I hI E hE
  char_zero_scheme_condition_2 := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ hφ hI' hle_121
    rw [B.smooth_scheme_resolution h_loc_1568 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) hle_121,
      B.smooth_scheme_resolution h_loc_1568 k X p I hI E hE]
    exact B.scheme_induction_center hB k X p I hI E hE X' p' φ hφ hI' hle_121
  char_zero_scheme_condition := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ _ hφ hI' hle_121
    rw [B.smooth_scheme_resolution h_loc_1568 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) hle_121,
      B.smooth_scheme_resolution h_loc_1568 k X p I hI E hE]
    exact B.scheme_induction_transform hB k X p I hI E hE X' p' φ hφ hI' hle_121

end SpecializationInduction

end SchemeGeometry_7
