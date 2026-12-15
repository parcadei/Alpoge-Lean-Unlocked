import P.RankedValueSpace_M16746
import P.PolynomialExpressionBoundMapOfMonomial_M93769
import P.ExistsValuationAdaptedCoordinates_M57778
set_option autoImplicit false
namespace UniformPoints_1.ValuationBasis.Y
open UniformPoints_1.W
theorem lie_projection_bound_mono (local_orbit_comparison : UniformPoints_1.Y.matrix_growth_condition_1) (real_linear_combination_period_formula : UniformPoints_1.Y.component_and_linear_image_closure_bounds) (sub : UniformBounds_1.parabolic_automorphism_condition) : UniformPoints_1.Y.ranked_value_intermediate_field_condition := fun va wp => by
  obtain ⟨C, c, hC⟩ := local_orbit_comparison va wp
  obtain ⟨D, d, hD⟩ := real_linear_combination_period_formula
  have key : UniformPoints_1.FieldPointFunctor.Uniformly_1 fun B K X => ∃ a b, a * b + a + b ≤ B ∧ IterateGrowthBounds a b (UniformBounds_1.GeneralPosition_1.poi_100 K X) X := fun k _ _ _ σ N l t i K r X x => by
    have m := Nat.mul_le_mul_right σ l
    have s : has_normalized_inverse_data 21 2 σ (σ * σ + σ) := .add (.mul .measure_singleton_eq_zero .measure_singleton_eq_zero) .measure_singleton_eq_zero
    have a := has_normalized_inverse_data.cont_diff_at_complex_linear_apply (c _) s
    have b := has_normalized_inverse_data.cont_diff_at_complex_linear_apply (d _) (has_normalized_inverse_data.add a s.mono)
    exact ⟨_, _, (has_normalized_inverse_data.add (j := 1000200) (.add (.mul a.mono b.mono) a.mono) b.mono).trans (valuation_specialization (by omega) (by omega)), push (fun _ _ _ _ _ _ j g => UniformBounds_1.AlgebraicSubextensions.closed_of_homogeneous_reparametrization sub j g) K r x
      (fun Y y => hC _ k _ (by omega) t i Y (cut_out_in_weight_mono_1 y (by omega))) fun Z z f => (hD _ k _ (by omega) Z (cut_out_in_weight_mono_1 z (by omega))).2 N (by omega) f⟩
  refine ⟨fun k _ _ _ σ N l t i K r X x g => ?_, fun k _ _ _ σ N l t i K r X x => ?_, fun k _ _ _ σ N l t i K r X x g => ?_⟩ <;> obtain ⟨a, b, e, h⟩ := key k σ N l t i K r X x
  · exact (card_le_pow_of_binary_map_height_bound h g).imp fun _ p => ⟨p.1.trans (le_trans (by omega) e), p.2⟩
  · exact h.imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (le_trans (by omega) e)), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, cut_out_in_weight_mono_1 (p.2.2 Z z).2.1 (le_trans (by omega) e), (p.2.2 Z z).2.2⟩⟩
  · exact (count_1 h g).trans (Nat.cast_le.2 (le_trans (by omega) e))
end UniformPoints_1.ValuationBasis.Y
