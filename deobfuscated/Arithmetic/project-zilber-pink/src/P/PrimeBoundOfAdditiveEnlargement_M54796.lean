module

public import P.EventuallyPrimeBound_M62650
public import P.RankMapEvalEq_M72865
public import P.HypersurfaceStabilizerCondition_M88585
public import P.UnimodularTupleEstimate_M35638

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem prime_bound_of_additive_enlargement {C : ℝ} (hC : 90 + 96 ≤ C) : d.prime_measure_condition C := by
  intro k E h₀
  refine ⟨PolynomialMatrixMethods.hypersurface_stabilizer_condition E, PolynomialMatrixMethods.hypersurface_stabilizer_nonneg E,
    fun s => PolynomialMatrixMethods.quadratic_logarithmic_valuation_bound d E (prime_bound_of_large_constant d le_rfl) hC h₀ s, ?_⟩
  intro u ℓ z' R' hu hoff fin hz
  exact PolynomialMatrixMethods.projection_coloring_sum_estimate d E ℓ h₀ hu hoff fin hz

end com_125.EquivariantRadialContraction
