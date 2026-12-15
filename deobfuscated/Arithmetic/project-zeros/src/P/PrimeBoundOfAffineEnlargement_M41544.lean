module

public import P.EventuallyPrimeFinsetCondition_M01621
public import P.PolynomialCostLeIterate_M63701
public import P.UnimodularTupleEstimate_M35638

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem prime_bound_of_affine_enlargement {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.pair_weight_bound_with_prime_errors C := by
  intro k E p hp
  obtain ⟨hD, hlo_101⟩ := PrimeMatrixEstimates.exists_prime_weight_error d E (by norm_num : (0 : ℝ) ≤ 90)
    (prime_bound_of_large_constant d le_rfl) hC hp
  exact ⟨DenseRationalPlaceSystem.weight_parity_of_ne_zero E.toData_1 E.fin (PrimeMatrixEstimates.eventually_ne_zero_mod_prime ℚ hp), hD, hlo_101⟩

end com_125.EquivariantRadialContraction
