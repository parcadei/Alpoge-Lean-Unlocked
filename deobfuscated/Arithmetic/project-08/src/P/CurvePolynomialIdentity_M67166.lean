module
public import P.LaurentCurve_M05031

@[expose] public section

namespace Corollaries_1

open PowerSeries

theorem curve_polynomial_identity : weierstrass_specialization_condition_1 := by
  intro h_arg_7605 h_loc_8475 h_arg_9870 K _ _ p j₀ a b l θ T x₁ h_arg_11591 hp five_le_prime_1 hπ hT h₁ hₗ h_loc_21134
  obtain ⟨φ, hφ⟩ := h_arg_7605 K p j₀ a b l θ T x₁ h_arg_11591 hp five_le_prime_1 hπ hT h₁ hₗ h_loc_21134
  exact ⟨coeff 1 φ, φ, h_loc_8475 K p j₀ a b l θ T x₁ h_arg_11591 φ hp five_le_prime_1 hπ hT h₁ hₗ h_loc_21134 hφ,
    h_arg_9870 K p j₀ a b l θ T x₁ h_arg_11591 φ hp five_le_prime_1 hπ hT h₁ hₗ h_loc_21134 hφ, hφ.2⟩

end Corollaries_1
