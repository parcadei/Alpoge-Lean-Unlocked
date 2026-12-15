import P.FilteredPieceLeHomogeneousImage_M76554
import P.PolynomialSizeBoundsMono_M88914
import P.MordellBound_M70303
import P.PrimePowerWindowIteratedJump_M15377
import P.EffectiveFormBombieriLangHeight_M29224

namespace w_arith.PolynomialLinearAlgebra_1
open V.EffectiveForm_1

theorem mordell_bound_succ (n : ℕ) : mordell_bound_1 (n + 1) = jump_1 (mordell_bound_1 n) := Function.iterate_succ_apply' _ _ _

theorem mordell_growth_condition_holds : mordell_growth_condition := by
  rw [mordell_growth_condition, mordell_bound_succ 21, mordell_bound_succ 20]
  exact ⟨effective_form_bombieri_lang_height _ (effective_form_bombieri_lang_height _ Cone.computable_iterated_ackermann_jump), fun _ _ pos le =>
    Genus_1.height_bound_of_prime_power_window DenseRationalPlaceSystem.absolute_value_condition_6 Genus_1.real_matrix_finite_family_condition.exists_universal_chart_overlap Genus_1.polynomial_and_valuation_bounds.1 Genus_1.filtered_piece_le_homogeneous_image
      Genus_1.polynomial_and_valuation_bounds.2.1 Cone.prime_power_window_iterated_jump (Cone.stable_lift_iterated_ackermann_jump _ fun _ => le_rfl) pos le⟩

theorem point_height : sharp_mordell_count_condition := Genus_1.sharp_mordell_count_of_sharp_mordell_bounds DenseRationalPlaceSystem.absolute_value_condition_6 mordell_growth_condition_holds.2

end w_arith.PolynomialLinearAlgebra_1
