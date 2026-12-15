import P.EffectiveBoundConditionHolds_M32890
import P.DegreeAndGrowthConditions_M02883
import P.EffectiveFormBombieriLangHeight_M29224

namespace Corollaries_1.DifferentialMatrixModel
open w_arith w_arith.V w_arith.V.EffectiveForm_1

noncomputable def computable_growth : ℕ → ℕ := jump_1 w_arith.VojtaEffective_1.vojtaConst_1

theorem computable_auxiliary_function : Computable computable_growth :=
  effective_form_bombieri_lang_height _ VojtaEffective_1.computable_vojta_constant_and_bounds.1

theorem prime_power_window_vojta_const : Num_100 w_arith.VojtaEffective_1.vojtaConst_1 := by
  have base := (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).1
  have step : ∀ i, Num_100 (jump_1^[i] (baseBound_1 E.constantZero_1 blockSize_1)) := fun i => by
    induction i with
    | zero => exact base
    | succ i ih => rw [Function.iterate_succ_apply']; exact (polynomial_presentation_property _ ih).2.2.1
  exact step 7

theorem computable_growth_spec : linear_ideal_degree_growth_condition computable_growth := by
  have h_loc_9426 : theta_locus_at 1 VojtaEffective_1.vojtaConst_1 computable_growth :=
    ⟨prime_power_window_vojta_const, fun b => by rw [Function.iterate_one]; exact le_of_eq rfl⟩
  have frames : uniform_arithmetic_bounds_1 VojtaEffective_1.vojtaConst_1 fun g d => VojtaEffective_1.vojtaConst_1 (g + d) := by
    have h := VojtaEffective_1.uniform_vojta_faltings_bounds
    unfold faltings_coset_bound at h
    exact h
  exact (degree_and_growth_conditions h_loc_9426).1 frames

end Corollaries_1.DifferentialMatrixModel
