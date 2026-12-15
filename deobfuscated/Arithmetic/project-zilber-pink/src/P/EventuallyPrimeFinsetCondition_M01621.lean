module
public import P.GeneratedSublatticeOfWeightParity_M54562
import P.PolynomialCostLeIterate_M63701

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem eventually_prime_finset_condition_1 : ∀ᶠ C in atTop, d.pair_weight_bound_with_prime_errors C := by
  obtain ⟨C₀, recursive_weight_bound, h₀⟩ := (d.eventually_prime_finset_condition.and (eventually_ge_atTop (0 : ℝ))).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨DenseRationalPlaceSystem.weight_parity_of_ne_zero E.toData_1 E.fin (PrimeMatrixEstimates.eventually_ne_zero_mod_prime ℚ hp),
    PrimeMatrixEstimates.exists_prime_weight_error d E h₀ recursive_weight_bound hC hp⟩

end SubspaceDegree
end Ari_102
