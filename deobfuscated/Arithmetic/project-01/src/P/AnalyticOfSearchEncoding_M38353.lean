import P.DifferentialHeightData_M94968
import P.ExistsBihomogeneousCoordinates_M80145
set_option autoImplicit false

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem analytic_of_search_encoding : height_data_analytic_differential_condition := by
  intro A _ _ n T
  obtain ⟨exists_uniform_adjoint_residual_bound, st, re⟩ := uniform_lie_comparison.filtration_data_of_injective_cast n (prime_ideal_extension_step n) fun _ => rfl
  have s : ∀ T : A, exists_combined_theta_data n T = Polynomial.aeval T (uniform_lie_comparison.map_aeval_eq_zero_of_ker_le n (prime_ideal_extension_step n)) := fun T => uniform_lie_comparison.germ_span_eq_of_mutual_mem T
  refine ⟨fun T' X h => ⟨fun k => uniform_lie_comparison.intertwining_of_right_inverse h _, ?_⟩, fun R T' a b c d => ?_,
    fun g => uniform_lie_comparison.exists_bihomogeneous_coordinates exists_uniform_adjoint_residual_bound st g (fun k => thi_100 n k T) (exists_combined_theta_data n T) (fun _ => rfl) (s T), fun V _ _ ρ k v l h => ⟨fun j _ => ?_, ?_⟩⟩
  · rw [s, s]
    exact uniform_lie_comparison.intertwining_of_right_inverse h _
  · rw [s, s]
    exact uniform_lie_comparison.rel re R a b c d
  · refine (uniform_lie_comparison.isolate_weight_component ρ h _).trans ?_
    rw [uniform_lie_comparison.ev exists_uniform_adjoint_residual_bound j l, ite_smul, one_smul, zero_smul]
  · rw [s, uniform_lie_comparison.isolate_weight_component ρ h, uniform_lie_comparison.linearized_chart_map_eval exists_uniform_adjoint_residual_bound l]

end ProjectiveVarieties_1.centralizes_rational_vector
