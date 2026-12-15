import P.ExistsUniformAdjointResidualBound_M47487
import P.AevalPderivPolynomialAeval_M58356

set_option autoImplicit false
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem analytic_measure_of_contraction : smooth_family_condition_1 := by
  intro n F F' Z _ _ _ _ _ _ _ ν _ φ K f hφ ⟨hK, hf, h0⟩
  have cf : HasCompactSupport f := .intro hK h0
  have := FiniteDimensional.complete ℝ F'
  exact ⟨fun m u hm m0 _ h => finitary_prime_condition.exists_rescaled_parameter_bounds hφ (g := fun y => ‖f y‖) (u := fun y => ‖u y‖) hf.continuous.norm cf.norm hm m0 (fun _ => norm_nonneg _) h,
    fun c ε hc hε => ⟨⟨hK.cthickening, finitary_prime_condition.jacobian_common_zero hφ hc hf cf, finitary_prime_condition.ultrametric_theta_torsion_criterion h0 hε⟩, fun y => (finitary_prime_condition.aev_100 hφ hc hf cf y).2⟩⟩

end ProjectiveVarieties_1.centralizes_rational_vector
