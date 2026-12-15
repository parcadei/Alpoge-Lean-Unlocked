import P.PrimePowerWindowIterateJump_M56780
import P.DiscriminantErrorAbsorption_M00055
import P.SubmoduleDescent_M26322
import P.PrimePowerWindowIteratedJump_M15377

namespace w_arith.PolynomialLinearAlgebra_1
open V.EffectiveForm_1 valuation_operator_compatibility.CartierDivisor

theorem mordell_height_condition_holds : mordell_height_condition := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[23] G = f (f (f (f^[20] G))) := fun _ _ => rfl
  have h := Cone.prime_power_window_iterated_jump.jump_1.jump_1
  rw [mordell_height_condition, mordell_bound_1, three]
  exact ⟨effective_form_bombieri_lang_height _ (effective_form_bombieri_lang_height _ (effective_form_bombieri_lang_height _ Cone.computable_iterated_ackermann_jump)),
    iteration_growth_of_lift DenseRationalPlaceSystem.absolute_value_condition_6 submodule_descent ⟨h, h.iterate_pow_le_jump (i := 1) (by norm_num)⟩
      (valuation_operator_compatibility.prime_power_window_iterate_jump_1 _ Cone.prime_power_window_iterated_jump (Cone.stable_lift_iterated_ackermann_jump _ fun _ => le_rfl))⟩

theorem sharp_mordell_bound_holds_1 : sharp_mordell_bound_9 := (sharp_mordell_bounds_of_abs_value_and_growth DenseRationalPlaceSystem.absolute_value_condition_6 mordell_height_condition_holds.2).1

theorem sharp_mordell_height_condition_holds_1 : sharp_mordell_height_condition_2 := (sharp_mordell_bounds_of_abs_value_and_growth DenseRationalPlaceSystem.absolute_value_condition_6 mordell_height_condition_holds.2).2

end w_arith.PolynomialLinearAlgebra_1
