import P.ResidueCongrMul_M87249
import P.EffectiveBoundConditionHolds_M32890

namespace Corollaries_1.LogCotangent_1
open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1

private theorem base_bound_prime_power_window : Num_100 (baseBound_1 E.constantZero_1 blockSize_1) :=
  (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).1

private theorem theta_locus_of_add_eq (i j k : ℕ) (h : i + j = k) :
    theta_locus_at i (w_arith.V.EffectiveForm_1.jump_1^[j] (baseBound_1 E.constantZero_1 blockSize_1)) (w_arith.V.EffectiveForm_1.jump_1^[k] (baseBound_1 E.constantZero_1 blockSize_1)) :=
  ⟨base_bound_prime_power_window.prime_power_window_iterate_jump_1 j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

theorem exists_intermediate_extension : has_intermediate_extension := by
  have wed_100 : vojtaConst_1 = w_arith.V.EffectiveForm_1.jump_1^[7] (baseBound_1 E.constantZero_1 blockSize_1) := rfl
  have hlo_168 : Num_100 vojtaConst_1 := by rw [wed_100]; exact base_bound_prime_power_window.prime_power_window_iterate_jump_1 7
  have hsize : Pol_100.EquivariantRadialContraction vojtaConst_1 := by rw [wed_100]; exact effective_bound_condition_holds _ _ (theta_locus_of_add_eq 3 4 7 rfl)
  have hquot : quot_of_size_height_bound (w_arith.V.EffectiveForm_1.jump_1^[6] (baseBound_1 E.constantZero_1 blockSize_1)) :=
    effective_faltings_coset_bound_holds _ _ (theta_locus_at.lift (i := 0) (theta_locus_of_add_eq 1 5 6 rfl))
  have h_loc_988 : Pol_100.EquivariantRadialContraction (w_arith.V.EffectiveForm_1.jump_1^[6] (baseBound_1 E.constantZero_1 blockSize_1)) := effective_bound_condition_holds _ _ (theta_locus_of_add_eq 3 3 6 rfl)
  have hlift : Lift (w_arith.V.EffectiveForm_1.jump_1^[6] (baseBound_1 E.constantZero_1 blockSize_1)) vojtaConst_1 :=
    by rw [wed_100]; exact theta_locus_at.lift (i := 0) (theta_locus_of_add_eq 1 6 7 rfl)
  have log_height_rat_cast_le_1 : Field.sized_number_field_absolute_value_condition vojtaConst_1 := Field.lift_radial_finite_bound _ _ hlift h_loc_988 hquot
  have hlift' : Lift vojtaConst_1 (w_arith.V.EffectiveForm_1.jump_1 vojtaConst_1) :=
    theta_locus_at.lift (i := 0) ⟨hlo_168, fun b => by rw [zero_add, Function.iterate_one]⟩
  exact has_intermediate_extension.local_height_error_of_polynomial_bounds FieldExtensionData.finite_type_field_condition FieldExtensionData.integral_extension_principle
    (GeometricAuxiliaryHypotheses.radial_polynomial_lifting _ _ hlift' hsize log_height_rat_cast_le_1 uniform_vojta_faltings_bounds)

end Corollaries_1.LogCotangent_1
