import P.WittCoordinateLift_M74378
import P.ExistsExponentialCountingParameters_M94145
set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.PolynomialEvaluation_13
open MvPolynomial Filter Ana_100.A

theorem ideal_prime_condition_of_absolute_value (group_preserves_bilinear_form : intermediate_field_continuity) (dom : local_conjugate_weight_compatibility) (compact_chart_density_gluing : padic_complex_absolute_value_condition) : estimate_le_of_index_le.eventually_root_algebra_compatible := by
  intro ι _ p Z h zp int_109
  obtain ⟨r, π, v, l, i⟩ := exists_integer_basis_of_coeff_bound h
  obtain ⟨B, constantZero_1, hB⟩ := exists_nowhere_zero_evaluation group_preserves_bilinear_form dom h i int_109
  obtain ⟨a, e, h1, h2⟩ := exists_uniform_relation_bounds compact_chart_density_gluing v
  have z : ∀ x ∈ Z, ∀ g ∈ p, eval x g = 0 := fun x q g o => zp q o
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop a, eventually_ge_atTop e, eventually_ge_atTop B.totalDegree] with b evr_100 blm_100 def_100 par_102
  refine ⟨r, evr_100, a, blm_100, ⟨π, B, l, constantZero_1, par_102, hB⟩, fun π' l' => ?_, fun A dA => or_iff_not_imp_left.2 fun n π' l' => ?_⟩
  · obtain ⟨C, C0, bounded_relation_complexity_of_projection, q⟩ := h1 π' l'
    exact ⟨C, C0, bounded_relation_complexity_of_projection, fun x o => (exists_computable_phase_bound π' C x).symm.trans (z x o _ q)⟩
  · obtain ⟨C, C0, bounded_relation_complexity_of_projection, Q, q⟩ := h2 A (fun o => n fun x u => z x u A o) dA π' l'
    refine ⟨C, C0, bounded_relation_complexity_of_projection.trans def_100, fun x o => ?_⟩
    have := z x o.1 _ q
    rwa [map_sub, map_mul, o.2, zero_mul, zero_sub, neg_eq_zero, exists_computable_phase_bound] at this

end estimate_le_of_index_le.PolynomialEvaluation_13
