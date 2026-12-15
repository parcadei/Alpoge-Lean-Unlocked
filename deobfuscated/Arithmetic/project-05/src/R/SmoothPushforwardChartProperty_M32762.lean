import Mathlib
import R.ExistsCommonNumberField_M94334
import R.IdealSheafImageEqKernel_M61719
import R.ChartConditionIffExistsCoordinates_M86516
import R.EtaleCoordinateChart_M97060
import R.AffineModelClosedImmersion_M12063
import R.ExistsCompatibleStageIso_M42062
import R.AffineTargetData_M21731
import R.SmoothPushforward_M01475
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.FiniteBlowupSequenceOfRelation_M95276

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace AffineTargetData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem embedding_comp_structure (G : AffineTargetData k Y p) {A' : Scheme.{u}}
    (q : A' ⟶ Spec (CommRingCat.of k)) (τ : G.base_scheme ⟶ A')
    (hτ : τ ≫ q = G.structure_morphism_1) :
    (G.emb ≫ τ) ≫ q = p := by
  rw [Category.assoc, hτ, G.comp_eq]

def smooth_affine_target_data (G : AffineTargetData k Y p) (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.base_scheme ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData)) :
    AffineTargetData k Y p :=
  relative_scheme_data A' q (G.emb ≫ τ) exists_det_difference_representation (embedding_comp_structure G q τ hτ) h_loc_23664

@[simp]
theorem affine_target_chart_map (G : AffineTargetData k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.base_scheme ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData)) :
    (G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).base_scheme = A' := rfl

@[simp]
theorem affine_target_chart_ideal (G : AffineTargetData k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.base_scheme ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData)) :
    (G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).structure_morphism_1 = q := rfl

@[simp]
theorem affine_target_chart_compatibility (G : AffineTargetData k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.base_scheme ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData)) :
    (G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).emb = G.emb ≫ τ := rfl

private theorem ideal_image_kernel {distinguished_element A A' : Scheme.{u}} (e : distinguished_element ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion e] (σ : A ⟶ A') :
    ideal_sheaf_image_1 σ (Scheme.Hom.ker e) = Scheme.Hom.ker (e ≫ σ) :=
  (Scheme.Hom.ker_comp e σ).symm

theorem polynomial_data_base_change [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AffineTargetData k Y p) (NaturalScalarFamilyCondition : scheme_data_type.{u}) (hAlg : SmoothPushforward NaturalScalarFamilyCondition)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.base_scheme ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : relative_morphism_condition q τ c) :
    blowup_sequences_compatible τ (G.assemble_scheme_data NaturalScalarFamilyCondition).blowup_sequence_1
      ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition).blowup_sequence_1 := by
  have h_loc_2541 : ideal_sheaf_image_1 τ (Scheme.Hom.ker G.emb) = Scheme.Hom.ker (G.emb ≫ τ) :=
    ideal_image_kernel G.emb τ
  have blo_104 : is_admissible_center (ideal_sheaf_image_1 τ (Scheme.Hom.ker G.emb)) := by
    rw [h_loc_2541]; exact exists_det_difference_representation
  have key : ∀ (J : A'.IdealSheafData) (hJ' : is_admissible_center J),
      J = Scheme.Hom.ker (G.emb ≫ τ) →
      blowup_sequences_compatible τ (G.assemble_scheme_data NaturalScalarFamilyCondition).blowup_sequence_1
        (NaturalScalarFamilyCondition k A' q J hJ' ([] : List A'.IdealSheafData) h_loc_23664).toBlowupSequence_1 →
      blowup_sequences_compatible τ (G.assemble_scheme_data NaturalScalarFamilyCondition).blowup_sequence_1
        ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition).blowup_sequence_1 := by
    rintro J hJ' rfl h
    exact h
  exact key _ blo_104 h_loc_2541
    (hAlg.pushforward k G.base_scheme A' G.structure_morphism_1 q τ hτ c hc hcodim
      (Scheme.Hom.ker G.emb) G.scheme_witness_spec blo_104 G.chosen_scheme_property h_loc_23664)

theorem smooth_pushforward_chart_property [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (G : AffineTargetData k Y p) (NaturalScalarFamilyCondition : scheme_data_type.{u}) (hAlg : SmoothPushforward NaturalScalarFamilyCondition)
    (hw : scheme_admissible NaturalScalarFamilyCondition)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.base_scheme ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : relative_morphism_condition q τ c) :
    (scheme_of_admissible_data NaturalScalarFamilyCondition hw k Y p G).isomorphic_blowup_sequences
      (scheme_of_admissible_data NaturalScalarFamilyCondition hw k Y p (G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664)) := by
  have P : AffineModelClosedImmersion (G.assemble_scheme_data NaturalScalarFamilyCondition)
      ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition) :=
    @AffineModelClosedImmersion.closed_immersion_of_sequence k _ _ Y _ p _ (G.assemble_scheme_data NaturalScalarFamilyCondition)
      ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition) τ
      (inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)) rfl
      (polynomial_data_base_change G NaturalScalarFamilyCondition hAlg A' q τ hτ exists_det_difference_representation h_loc_23664 c hc hcodim)
  exact P.induced_blowup_sequence_compatible (hw k Y p G) (hw k Y p (G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664))

private theorem affine_target_change [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AffineTargetData k Y p) (NaturalScalarFamilyCondition : scheme_data_type.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.base_scheme ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData)) :
    (G.assemble_scheme_data NaturalScalarFamilyCondition).emb ≫
        (show (G.assemble_scheme_data NaturalScalarFamilyCondition).base_scheme ⟶
            ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition).base_scheme from τ) =
      ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition).emb := rfl

private theorem affine_target_compatibility [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AffineTargetData k Y p) (NaturalScalarFamilyCondition : scheme_data_type.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.base_scheme ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData)) :
    AlgebraicGeometry.IsClosedImmersion
      (show (G.assemble_scheme_data NaturalScalarFamilyCondition).base_scheme ⟶
          ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition).base_scheme from τ) :=
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)

def change_ambient_scheme [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AffineTargetData k Y p) (NaturalScalarFamilyCondition : scheme_data_type.{u}) (hAlg : SmoothPushforward NaturalScalarFamilyCondition)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.base_scheme ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : relative_morphism_condition q τ c) :
    AffineModelClosedImmersion (G.assemble_scheme_data NaturalScalarFamilyCondition)
      ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition) :=
  @AffineModelClosedImmersion.closed_immersion_of_sequence k _ _ Y _ p _ (G.assemble_scheme_data NaturalScalarFamilyCondition)
    ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition) τ
    (affine_target_compatibility G NaturalScalarFamilyCondition A' q τ hτ exists_det_difference_representation h_loc_23664)
    (affine_target_change G NaturalScalarFamilyCondition A' q τ hτ exists_det_difference_representation h_loc_23664)
    (polynomial_data_base_change G NaturalScalarFamilyCondition hAlg A' q τ hτ exists_det_difference_representation h_loc_23664 c hc hcodim)

theorem affine_target_smooth_pushforward [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : AffineTargetData k Y p) (NaturalScalarFamilyCondition : scheme_data_type.{u}) (hAlg : SmoothPushforward NaturalScalarFamilyCondition)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.base_scheme ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.structure_morphism_1)
    (exists_det_difference_representation : is_admissible_center (G.emb ≫ τ).ker)
    (h_loc_23664 : ideal_sheaves_over_field q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : relative_morphism_condition q τ c) :
    (G.change_ambient_scheme NaturalScalarFamilyCondition hAlg A' q τ hτ exists_det_difference_representation h_loc_23664 c hc hcodim).scheme_map =
      (show (G.assemble_scheme_data NaturalScalarFamilyCondition).base_scheme ⟶
          ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition).base_scheme from τ) :=
  @AffineModelClosedImmersion.induced_sequence_map_base k _ _ Y _ p _ (G.assemble_scheme_data NaturalScalarFamilyCondition)
    ((G.smooth_affine_target_data A' q τ hτ exists_det_difference_representation h_loc_23664).assemble_scheme_data NaturalScalarFamilyCondition) τ
    (affine_target_compatibility G NaturalScalarFamilyCondition A' q τ hτ exists_det_difference_representation h_loc_23664)
    (affine_target_change G NaturalScalarFamilyCondition A' q τ hτ exists_det_difference_representation h_loc_23664)
    (polynomial_data_base_change G NaturalScalarFamilyCondition hAlg A' q τ hτ exists_det_difference_representation h_loc_23664 c hc hcodim)

end AffineTargetData

end SchemeGeometry_7

end
