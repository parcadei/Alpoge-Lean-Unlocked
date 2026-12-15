import P.ProjectiveImageCriterion_M06805
import P.Value_M83667

namespace w_arith.PolynomialLinearAlgebra_1.Field

theorem scheme_setting_of_height_bounds (m : zilber_pink_height_condition_1) (n : PolynomialHeights_1.global_abs_value_bound) (o : PolynomialHeights_1.finite_place_subring_valuation_extension) : SchemeSetting_1 := by
  intro F K _ _ _ _ g j pos hK ht
  obtain ⟨card_mul_error_le, ⟨C, hC, hd, e⟩, good⟩ := m F K g j pos hK ht
  refine ⟨⟨e ▸ n F g C pos (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit hC hd, card_mul_error_le⟩, fun w hw h => ?_⟩
  obtain ⟨O, D, μ, Φ, hO, hD, hd', hΦ, e'⟩ := good w h
  exact o F g _ w O D μ Φ pos hO hw hD hd' hΦ e'

end w_arith.PolynomialLinearAlgebra_1.Field
