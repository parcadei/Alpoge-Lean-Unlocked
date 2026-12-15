import P.LocalDegreeErrorBound_M18539
import P.FinitePointModificationCongr_M12300
import P.LocalizedIndicatorWeightSubEq_M07097

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace reduction_evaluation_identity_1

theorem projective_point_affine_coordinates {A : MaskedCoefficientBounds} (π : A.IntegralFieldRealization) (s : A.Pol_101) : field_range_le_of_ratios_generate (witt_to_projective_point (π.2 s)) = (Pair.exists_residue_specialization π s, 1) := by
  simp [witt_to_projective_point, field_range_le_of_ratios_generate, Pair.exists_residue_specialization, WittVector.constantCoeff_apply]

end reduction_evaluation_identity_1

open reduction_evaluation_identity_1 in
theorem reduction_evaluation_identity : reduction_evaluation_identity_1 := by
  intro A k R H N z C π E' s h_loc_10644 hinj hoff
  have inj : Function.Injective (fun v => residue_point_over_closure (N v : ZMod π.1)) :=
    number_field_zeta_condition.PrimeResidues_4.injective_of_injective_mod.comp hinj
  unfold perfect_field_interpolant
  rw [PrimeLocalAnalysis.finite_point_modification_eq_data π.1 _ _ _ E' (fun v => residue_point_over_closure (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), projective_point_affine_coordinates, E'.fiber_value_eq_of_criterion hoff]
  · simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, h_loc_10644.1 v, C.exists_factorial_unit_threshold_of_std v, cast_int_matrix, residue_point_over_closure, field_range_le_of_ratios_generate]
  · rw [inj.extend_apply, h_loc_10644.2.1 v, C.scaled_pair_sum v]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures
