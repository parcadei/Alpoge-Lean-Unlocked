import P.GrowthDualityHypotheses_M48503
import P.BaseBoundPrimePowerWindow_M98783
import P.PrimePowerWindowVojtaConst_M56021
import P.LogHeightIntLeOfAbsLe_M59062
import P.EffectiveFormBoundMono_M84519
import P.EffectiveFormBoundMono_M89736

namespace Corollaries_1.LogCotangent_1
open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 w_arith.NatBounds.GeneratedCotangent_1

private theorem base_bound_prime_power_window : Num_100 (baseBound_1 E.constantZero_1 blockSize_1) :=
  (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).1

private theorem theta_locus_of_add_eq (i j k : ℕ) (h : i + j = k) :
    theta_locus_at i (w_arith.V.EffectiveForm_1.jump_1^[j] (baseBound_1 E.constantZero_1 blockSize_1)) (w_arith.V.EffectiveForm_1.jump_1^[k] (baseBound_1 E.constantZero_1 blockSize_1)) :=
  ⟨base_bound_prime_power_window.prime_power_window_iterate_jump_1 j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

private theorem lift_of_iterate_bound {G' : ℕ → ℕ} (h : ∀ b, w_arith.V.EffectiveForm_1.jump_1 vojtaConst_1 b ≤ G' b) : Lift vojtaConst_1 G' :=
  have blo_104 : Lift vojtaConst_1 (w_arith.V.EffectiveForm_1.jump_1 vojtaConst_1) :=
    theta_locus_at.lift (i := 0) ⟨prime_power_window_vojta_const, fun b => by rw [zero_add, Function.iterate_one]⟩
  ⟨prime_power_window_vojta_const, fun b => (blo_104.2 b).trans (h b)⟩

theorem stable_lift_family_jump : StableLiftFamily (w_arith.V.EffectiveForm_1.jump_1 vojtaConst_1) GrowthDualityHypotheses := by
  intro G' h
  have wed_100 : vojtaConst_1 = w_arith.V.EffectiveForm_1.jump_1^[7] (baseBound_1 E.constantZero_1 blockSize_1) := rfl
  have hle : ∀ b, vojtaConst_1 b ≤ G' b := fun b => (prime_power_window_vojta_const.le_jump_of_two_iterate_bounds b).trans (h b)
  have hL := lift_of_iterate_bound h
  have hsize : Pol_100.EquivariantRadialContraction vojtaConst_1 := stable_lift_family _ fun _ => le_rfl
  have h_loc_988 : Pol_100.EquivariantRadialContraction (w_arith.V.EffectiveForm_1.jump_1^[6] (baseBound_1 E.constantZero_1 blockSize_1)) := effective_bound_condition_holds _ _ (theta_locus_of_add_eq 3 3 6 rfl)
  have h_loc_7694 : quot_of_size_height_bound (w_arith.V.EffectiveForm_1.jump_1^[6] (baseBound_1 E.constantZero_1 blockSize_1)) :=
    effective_faltings_coset_bound_holds _ _ (theta_locus_at.lift (i := 0) (theta_locus_of_add_eq 1 5 6 rfl))
  have h_loc_2447 : Lift (w_arith.V.EffectiveForm_1.jump_1^[6] (baseBound_1 E.constantZero_1 blockSize_1)) vojtaConst_1 := by
    rw [wed_100]; exact theta_locus_at.lift (i := 0) (theta_locus_of_add_eq 1 6 7 rfl)
  have hquot : quot_of_size_height_bound vojtaConst_1 := effective_faltings_coset_bound_holds _ _ h_loc_2447
  have log_height_rat_cast_le_1 : Field.sized_number_field_absolute_value_condition vojtaConst_1 := Field.lift_radial_finite_bound _ _ h_loc_2447 h_loc_988 h_loc_7694
  have scaled_root_bound : Lang_1.specialized_root_height_bound vojtaConst_1 := Lang_1.number_field_extension_condition_holds_13 _ _ h_loc_2447 h_loc_7694
  have h_loc_7363 : Field.log_height_bound_of_nonvanishing vojtaConst_1 := stable_lift_family_1 _ fun _ => le_rfl
  exact ⟨stable_lift_family G' hle, Field.absolute_height_condition_holds_3, stable_lift_family_1 G' hle,
    stable_lift_family_vojta G' hle, Field.lift_radial_finite_bound _ _ hL hsize hquot, effective_faltings_coset_bound_holds _ _ hL,
    Lang_1.number_field_extension_condition_holds_13 _ _ hL hquot, Lang_1.number_field_extension_condition_holds_2 _ _ hL hsize h_loc_7363 scaled_root_bound,
    GeometricAuxiliaryHypotheses.radial_polynomial_lifting _ _ hL hsize log_height_rat_cast_le_1 uniform_vojta_faltings_bounds⟩

theorem lift_iterate_jump_1 {i j : ℕ} (hij : i < j) :
    theta_locus_at 1 (w_arith.V.EffectiveForm_1.jump_1^[i] vojtaConst_1) (w_arith.V.EffectiveForm_1.jump_1^[j] vojtaConst_1) := by
  refine ⟨prime_power_window_vojta_const.prime_power_window_iterate_jump_1 i, fun b => ?_⟩
  rw [Function.iterate_one, ← Function.iterate_succ_apply' w_arith.V.EffectiveForm_1.jump_1 i vojtaConst_1]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact prime_power_window_vojta_const.iterate_jump_le_add (i + 1) d b

end Corollaries_1.LogCotangent_1
