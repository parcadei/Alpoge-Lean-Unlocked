module
public import P.IsScalarMatrix_M39924

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Corollaries_1 AbcStatement_1 NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [CharZero F]

abbrev curve_coefficient_field (W : WeierstrassCurve F) : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ {jInv_1 W}

noncomputable def descended_curve (W : WeierstrassCurve F) : WeierstrassCurve (curve_coefficient_field W) :=
  WeierstrassCurve.ofJNe0Or1728 ⟨jInv_1 W, IntermediateField.mem_adjoin_simple_self ℚ (jInv_1 W)⟩

private noncomputable abbrev weierstrass_field_element (W : WeierstrassCurve F) : curve_coefficient_field W :=
  ⟨jInv_1 W, IntermediateField.mem_adjoin_simple_self ℚ (jInv_1 W)⟩

private lemma j_ne_zero {W : WeierstrassCurve F} (degree_budget : jInv_1 W ≠ 0) : weierstrass_field_element W ≠ 0 := by
  intro h
  exact degree_budget (congrArg Subtype.val h)

private lemma j_sub_special_ne_zero {W : WeierstrassCurve F} (hj₁ : jInv_1 W ≠ 1728) :
    weierstrass_field_element W - 1728 ≠ 0 := by
  intro h
  apply hj₁
  have h' := congrArg (algebraMap (curve_coefficient_field W) F) h
  rwa [map_sub, map_ofNat, map_zero, sub_eq_zero] at h'

private lemma j_invariant_of_descended_curve {W : WeierstrassCurve F} (degree_budget : jInv_1 W ≠ 0) (hj₁ : jInv_1 W ≠ 1728) :
    jInv_1 (descended_curve W) = weierstrass_field_element W := by
  have h₀ := j_ne_zero degree_budget
  have h₁ := j_sub_special_ne_zero hj₁
  rw [jInv_1, descended_curve, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
  field_simp

theorem canonical_model_discriminant_ne_zero {W : WeierstrassCurve F} (degree_budget : jInv_1 W ≠ 0) (hj₁ : jInv_1 W ≠ 1728) :
    (descended_curve W).Δ ≠ 0 := by
  rw [descended_curve, WeierstrassCurve.ofJNe0Or1728_Δ]
  exact mul_ne_zero (pow_ne_zero _ (j_ne_zero degree_budget)) (pow_ne_zero _ (j_sub_special_ne_zero hj₁))

theorem map_j_invariant_eq {W : WeierstrassCurve F} (degree_budget : jInv_1 W ≠ 0) (hj₁ : jInv_1 W ≠ 1728) :
    algebraMap (curve_coefficient_field W) F (jInv_1 (descended_curve W)) = jInv_1 W := by
  rw [j_invariant_of_descended_curve degree_budget hj₁]
  rfl

theorem canonical_j_generates_field {W : WeierstrassCurve F} (degree_budget : jInv_1 W ≠ 0) (hj₁ : jInv_1 W ≠ 1728) :
    IntermediateField.adjoin ℚ {jInv_1 (descended_curve W)} = (⊤ : IntermediateField ℚ (curve_coefficient_field W)) := by
  apply IntermediateField.map_injective (curve_coefficient_field W).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  have h : (curve_coefficient_field W).val (jInv_1 (descended_curve W)) = jInv_1 W := map_j_invariant_eq degree_budget hj₁
  rw [h]

theorem j_field_finrank_le [NumberField F] (W : WeierstrassCurve F) :
    finrank ℚ (curve_coefficient_field W) ≤ finrank ℚ F :=
  Submodule.finrank_le (curve_coefficient_field W).toSubalgebra.toSubmodule

end Corollaries_1.SubspaceDegree
