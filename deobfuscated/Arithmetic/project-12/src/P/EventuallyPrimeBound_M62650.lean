module

public import P.GeneratedSublatticeOfWeightParity_M54562
import P.RankMapEvalEq_M72865
import P.HypersurfaceStabilizerCondition_M88585

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem eventually_prime_bound_1 : ∀ᶠ C in atTop, d.prime_measure_condition C := by
  obtain ⟨C₀, hC₀⟩ := d.eventually_prime_finset_condition.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨PolynomialMatrixMethods.hypersurface_stabilizer_condition E, PolynomialMatrixMethods.hypersurface_stabilizer_nonneg E, PolynomialMatrixMethods.quadratic_logarithmic_valuation_bound d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PolynomialMatrixMethods.projection_coloring_sum_estimate d E ℓ h₀ hu hoff fin hz⟩

end SubspaceDegree
end Ari_102
