import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.CurvePointBound_M13907
import P.MapWeierstrassPointSome_M20746

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.C

open WeierstrassCurve.Affine residue_matrix_condition_6.C.WeierstrassPolynomial_2

theorem weierstrass_arithmetic_law : residue_matrix_condition_6.C.weierstrass_arithmetic_condition_12 := by
  intro characteristic_locus h_arg_11088 _ _ _ _ _ φ l
  have hW : (MarkedLabel l).toAffine.map φ = (MarkedLabel (φ l)).toAffine := by
    ext <;> simp [MarkedLabel, exists_adjoin_generator_smul_sq]
  have exists_bezout_on_zero_locus : ∀ x y : characteristic_locus, (MarkedLabel l).toAffine.Nonsingular x y →
      (MarkedLabel (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((MarkedLabel l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : characteristic_locus, (fun _ y => φ y) x ((MarkedLabel l).toAffine.negY x y) =
      (MarkedLabel (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((MarkedLabel l).toAffine.map_negY φ x y).symm
  have h_le_7000 : ∀ x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2 : characteristic_locus, (MarkedLabel l).toAffine.Equation x1 mixed_anticommutator_eq_scaled_delta →
      (MarkedLabel l).toAffine.Equation deformed_anticommutator y2 → ¬(x1 = deformed_anticommutator ∧ mixed_anticommutator_eq_scaled_delta = (MarkedLabel l).toAffine.negY deformed_anticommutator y2) →
      (MarkedLabel (φ l)).toAffine.slope (φ x1) (φ deformed_anticommutator) ((fun _ y => φ y) x1 mixed_anticommutator_eq_scaled_delta) ((fun _ y => φ y) deformed_anticommutator y2) =
        φ ((MarkedLabel l).toAffine.slope x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2) := by
    intro x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2 _ _ _
    rw [← hW]
    exact (MarkedLabel l).toAffine.map_slope φ x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2
  have h_loc_14672 : ∀ x1 deformed_anticommutator t : characteristic_locus, φ ((MarkedLabel l).toAffine.addX x1 deformed_anticommutator t) =
      (MarkedLabel (φ l)).toAffine.addX (φ x1) (φ deformed_anticommutator) (φ t) := by
    intro x1 deformed_anticommutator t
    rw [← hW]
    exact ((MarkedLabel l).toAffine.map_addX φ x1 deformed_anticommutator t).symm
  have h_loc_21838 : ∀ x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta t : characteristic_locus,
      (fun _ y => φ y) ((MarkedLabel l).toAffine.addX x1 deformed_anticommutator t) ((MarkedLabel l).toAffine.addY x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta t) =
        (MarkedLabel (φ l)).toAffine.addY (φ x1) (φ deformed_anticommutator) ((fun _ y => φ y) x1 mixed_anticommutator_eq_scaled_delta) (φ t) := by
    intro x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta t
    rw [← hW]
    exact ((MarkedLabel l).toAffine.map_addY φ x1 mixed_anticommutator_eq_scaled_delta deformed_anticommutator t).symm
  have h_loc_10799 : ∀ x : characteristic_locus, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (map_weierstrass_point φ (fun _ y => φ y) exists_bezout_on_zero_locus)
      (map_weierstrass_point_neg φ (fun _ y => φ y) φ exists_bezout_on_zero_locus hneg φ.injective h_loc_10799 h_le_7000 h_loc_14672 h_loc_21838),
    map_weierstrass_point_injective φ (fun _ y => φ y) exists_bezout_on_zero_locus φ.injective h_loc_10799, fun x y h => ⟨exists_bezout_on_zero_locus x y h, rfl⟩⟩

end residue_matrix_condition_6.C
