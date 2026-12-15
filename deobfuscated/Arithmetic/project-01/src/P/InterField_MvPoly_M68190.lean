import P.FieldRangeLeOfRatiosGenerate_M86899
import P.DistLeOfRareResidueError_M95360
import P.OneLeValuationOfIntegralRatios_M96264
set_option autoImplicit false

open MvPolynomial ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

namespace UniformPoints_1.FieldArithmetic_3

theorem up (uniform_points_polynomial_condition_1 : UniformPoints_1.subfield_generation_condition) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.SubobjectUltraproduct := by
  rintro k F L _ _ _ _ _ _ _ _ K _ _ j cl ⟨hj, total_degree_aeval_le_sq⟩ σ _ _ u m f ⟨η, q, χ, A, B, i, D, top, exists_valuation_comparison_family, ir, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have top' := ValuedExtension.top (F := F) j η top hj
  obtain ⟨D', h_loc_15331, -⟩ := (exists_homogeneous_of_bounded_polynomial F L (IntermediateField.fg_def.2 ⟨_, Set.finite_range (j ∘ η), top'⟩) σ (j ∘ η ∘ some)
    (UniformBounds_1.RestrictedValuations.transcendence_under_algebraic_extension hj total_degree_aeval_le_sq exists_valuation_comparison_family.tb)).1
  have J : eval_complexity_bound D' (j ∘ u) = j (eval_complexity_bound D u) := by
    rw [eval_complexity_bound, eval_complexity_bound, AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun a b => UniformBounds_1.RestrictedValuations.power_series_map_of_derivations j exists_valuation_comparison_family.tb exists_valuation_comparison_family.dual h_loc_15331.dual a (u b))
  have ev := ValuedExtension.ev (F := F) j η q
  refine ⟨j ∘ η, algebraMap k F ∘ q, map (algebraMap k F) χ, map (algebraMap k F) A, map (algebraMap k F) B, i, D', top', h_loc_15331,
    ((uniform_points_polynomial_condition_1 k F (Option σ)).1 cl χ).2 ir, by rw [(ev χ).1, e1, map_zero], by rw [(ev χ).2, e2, map_zero], ?_, ?_, ?_, ?_⟩
  · rw [pderiv_map, (ev _).2]
    exact (_root_.map_ne_zero _).2 spe_100
  · rw [(ev _).2]
    exact (_root_.map_ne_zero _).2 finite_prime_condition_of_max_valuation_diff
  · rw [Function.comp_apply, integral_polynomial_hypothesis_of_aux_conditions, map_zero]
  · rw [(ev _).1, (ev _).1, eval_zero_combination_eq_sq, J, map_mul, map_mul, map_mul, map_pow, Function.comp_apply]

end UniformPoints_1.FieldArithmetic_3
