import P.PrimeResidueOfResidueMeasure_M44110

open scoped NNReal

namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.wit_100
open Ari_102 w_arith.E w_arith.E.SubmoduleLimitModel

theorem filtration_and_degree_permute : modular_counting_condition := by
  intro A d y R g hF hI
  exact ⟨hF.aeval_preserves_congruence g, Ari_102.number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute hI g, d.degree_invariant_of_weight_parity g hF⟩

theorem prime_modular_estimate_3 : prime_congruence_condition_10 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.density_shift_smul (k : ℝ≥0) 0 y
  rw [Ari_102.Mri_100.scalar_action_zero] at h
  rw [h, NNReal.coe_natCast]

theorem real_majorant_bound : modular_counting_of_residue_hypotheses := fun _ _ => filtration_and_degree_permute

theorem real_comparison_estimate : degree_bound_of_natural_scaling := fun _ _ => prime_modular_estimate_3

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.wit_100
