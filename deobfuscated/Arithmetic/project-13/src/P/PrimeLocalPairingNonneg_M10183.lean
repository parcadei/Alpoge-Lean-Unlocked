import P.AdjointGeneratingTriple_M27980
import P.DegreeBoundOfCoordinatesMem_M44989
import P.MaskedCoefficientBot_M86432
import P.IntegralFactorOfCommutingTransform_M78307

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

theorem prime_local_pairing_nonneg {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.GeneratedSublattice S)
    (hT : A.GeneratedSublattice T) : 0 ≤ prime_local_pairing A q S T := by
  have h : Real.log q * A.prime_local_discrepancy q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ S T := by
    have h' := (FinitePrimeBounds_1.summable_log_prime_discrepancy d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold prime_local_pairing ArithmeticHypotheses.subspace_pair_measure
  linarith

theorem multivariate_polynomial_condition_holds_7 : multivariate_polynomial_condition_29 := by
  intro A d q n S T hS hT
  refine ⟨prime_local_pairing_nonneg d q hS hT, ?_⟩
  have exists_weighted_homogeneous_monic_relation := d.generated_sup_and_bound hS hT
  have hb := DenseRationalPlaceSystem.local_mass_supermodular q d hS hT n
  have exh_100 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb exh_100
  simp only [Fintype.card_unit, Nat.cast_one] at exists_weighted_homogeneous_monic_relation
  unfold projective_residue_value prime_local_pairing ArithmeticHypotheses.subspace_pair_measure
  linarith [hb', exists_weighted_homogeneous_monic_relation]

end w_arith.E.BlockNormalForm
