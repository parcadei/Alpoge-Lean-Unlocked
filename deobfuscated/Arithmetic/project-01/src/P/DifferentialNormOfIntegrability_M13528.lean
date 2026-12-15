import P.IsIntegralOfPrimeLocalTests_M62199
import P.ContDiffAtSmulFderivApply_M69961

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem differential_norm_of_integrability : exterior_operator_data_nonempty → smooth_family_condition_1 → adjoint_bound_differential_continuity_condition → continuous_differentiability_condition_3 → exists_bounded_holomorphic_mean_square_limit := by
  intro hG hA hM hP n F _ _ _ y₀ R f hR hf hC hB
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  haveI : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  obtain ⟨m, ⟨G⟩⟩ := hG n
  obtain ⟨κ, hκ⟩ := hM.1 n
  obtain ⟨ρ, h1, h2, h3, h4⟩ := ComplexDifferentiability.eval_weighted_homogeneous_scale hκ.test.2.1 hκ.test.2.2 hκ.eventually_exists_algebraic_model hκ.mass (ε := R / 4) (by positivity)
  obtain ⟨u, hd, hz, ht⟩ := ComplexDifferentiability.exists_quartic_duplication_matrix hR h1 h2 h3 h4 (fun j f y => exists_simple_lie_algebra_realization j f y) (fun _ _ _ => rfl)
    (fun h m u hh hc hm h0 hu hb =>
      (hA n (Fin n → F) F ((Fin n → ℂ) × ℝ) (volume.prod (volume.restrict (Set.Icc 0 1))) (fun p => p.2 • p.1)
        (tsupport h) h (Continuous.measurable (by fun_prop))
        ⟨hc, hh, fun y hy => image_eq_zero_of_notMem_tsupport hy⟩).1 m u hm h0 hu hb) hf hC hB
  refine ⟨u, fun y hy => (((hP n (Fin m → ℂ) G).2.1 F u y (hd y)).2 (hz y hy)).differentiableWithinAt, ht, ?_⟩
  obtain ⟨C, hb⟩ := (isCompact_closedBall y₀ R).exists_bound_of_continuousOn hd.continuous.continuousOn
  exact ⟨C, fun y hy => hb y (ball_subset_closedBall hy)⟩

end ProjectiveVarieties_1.centralizes_rational_vector
