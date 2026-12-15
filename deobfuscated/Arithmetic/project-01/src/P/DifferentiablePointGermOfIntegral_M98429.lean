import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsColumnChoiceForDetProduct_M26259

set_option autoImplicit false

theorem ProjectiveVarieties_1.differentiable_point_germ_of_integral : ProjectiveVarieties_1.ReductionAndAtlasHypotheses → ProjectiveVarieties_1.UniformDehomogenizationBounds → ProjectiveVarieties_1.mem_base_ring_of_valuation_tests → ProjectiveVarieties_1.valuation_extension_condition_214 → ProjectiveVarieties_1.valuation_extension_condition_34 → ProjectiveVarieties_1.DifferentiablePointGerm := by
  intro _ _ ha fn matrix_transform_bound_mono_1 k L _ _ _ _ B _ fg σ _ _ D m g hD hg
  refine ProjectiveVarieties_1.ValuativeIntegrality.integral_of_derivation_valuation_bounds B fg (fn k L B fg) g fun _ _ _ => ha (integralClosure B L) L g fun O exists_monic_division_degree_bound h => ?_
  obtain ⟨u, h1, h2⟩ := hg O ⟨exists_monic_division_degree_bound, (ProjectiveVarieties_1.ValuativeIntegrality.exists_column_choice_for_det_product B 0 (fun _ _ => isIntegral_zero) O h).1⟩
  have j : ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound D u ∈ O := by
    rw [ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound, Matrix.det_apply']
    exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ =>
      (ProjectiveVarieties_1.ValuativeIntegrality.exists_column_choice_for_det_product B (D (τ i)) (matrix_transform_bound_mono_1 k L B fg _ (hD _)) O h).2 _ (h1 i))
  rw [one_mul] at h2
  exact (O.valuation_le_one_iff g).1 (h2.trans (pow_le_one' ((O.valuation_le_one_iff _).2 j) m))
