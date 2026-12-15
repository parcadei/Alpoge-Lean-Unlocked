module

public import P.AlgebraBoundMono_M13825
public import P.NormalizedGapBasisSum_M79771
public import P.ConjugateDiagonalQuadraticLe_M96901
public import P.PrimeFamilyMatrixEstimate_M10205
public import P.ConfigurationMeasureAdd_M77502
public import P.NonemptyNormalizedConfiguration_M71855

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations

theorem configuration_measure_compatibility (C : ClosedFlatFamily) (Z : NormalizedConfigurationModel C.F) : ∃ Δ, PrimeFamilyCompatibility configuration_space.ProjectiveKobayashiChain (configuration_measure Z.F) Δ := by
  refine configuration_family_conditions _ fun I E P hP => ?_
  refine prime_family_matrix_estimate_1 I E _ (Z.configuration_measure_add I E) (Z.configuration_measure_condition I E) P hP (prime_measure_approximation C Z I E) (fun ℓ hℓ => ?_)
    (configuration_measure_finite_test C Z P hP)
  have hp := hP ℓ hℓ
  rw [normalized_configuration_parameter_eq C hp Z]
  set Φ := flat_tensor_of_configuration C hp Z I E
  exact ⟨⟨Φ.algebra_bound_mono, Φ.theta_matrix_property, Φ.theta_scaling_of_val hp.ne_zero (prime_tensor_value_smul_prime C hp), Φ.theta_finite_comparison, Φ.flat_tensor_finite_condition, Φ.flat_tensor_coordinate_condition,
    Φ.conjugate_diagonal_quadratic_le Z⟩, Φ.quadratic_sub_le, Φ.theta_sum_property⟩

theorem exponent_growth_of_normalized_model (C : ClosedFlatFamily) (Z : NormalizedConfigurationModel C.F) : exponent_growth_condition :=
  let ⟨Δ, hΔ⟩ := configuration_measure_compatibility C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem lifted_constraint_subspace (C : ClosedFlatFamily) : exponent_growth_condition :=
  let ⟨Z⟩ := nonempty_normalized_configuration C.F (C.exists_homogeneous_substitution _ C.mem)
  exponent_growth_of_normalized_model C Z

end Ari_102.FiniteConfigurations
