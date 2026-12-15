import P.EffectiveBoundConditionHolds_M32890
import P.StableLiftOfPrimePowerWindow_M96912
import P.NumberFieldExtensionConditionHolds_M79809
import P.EffectiveFormBoundMono_M99113
import P.EffectiveFormBoundMono_M25880
import P.ExistsIntegralPolynomialRelation_M25240

namespace w_arith.VojtaEffective_1

open w_arith w_arith.V w_arith.V.EffectiveForm_1

def weierstrass_scale : ℕ → ℕ := jump_1 vojtaConst_1

theorem prime_power_window_vojta_const : Num_100 vojtaConst_1 :=
  (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).1.prime_power_window_iterate_jump_1 7

theorem weierstrass_faltings_coset_bound : Lang_1.uniform_exponent_degree_bounds weierstrass_scale (faltings_coset_bound weierstrass_scale) := by
  have hH := (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).1
  have hle : ∀ b, jump_1 (jump_1^[3] (baseBound_1 E.constantZero_1 blockSize_1)) b ≤ vojtaConst_1 b := by
    intro b
    rw [← Function.iterate_succ_apply' jump_1 3 (baseBound_1 E.constantZero_1 blockSize_1)]
    exact hH.iterate_jump_le_add 4 3 b
  have hS : Lang_1.prime_power_specialization_condition vojtaConst_1 :=
    Lang_1.stable_lift_of_prime_power_window_1 effective_bound_condition_holds effective_faltings_coset_bound_holds Field.bounded_polynomial_representation Lang_1.number_field_extension_condition_holds_13
      Lang_1.number_field_extension_condition_holds_2 hH vojtaConst_1 hle
  have blo_104 : theta_locus_at (0 + 1) vojtaConst_1 weierstrass_scale := by
    refine ⟨prime_power_window_vojta_const, fun b => ?_⟩
    rw [zero_add, Function.iterate_one]
    exact le_of_eq (by unfold weierstrass_scale; rfl)
  exact Lang_1.uniform_exponent_degree_bounds_of_lift vojtaConst_1 weierstrass_scale (theta_locus_at.lift blo_104) hS bombieri_lang_bound_of_vojta

theorem abc_valuation_condition_holds : AbcStatement_1.witt_lift_valuation_condition :=
  Lang_1.number_field_coordinate_bound _ _ weierstrass_faltings_coset_bound

end w_arith.VojtaEffective_1
