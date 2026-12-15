module

public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.RationalBoundOfScaledAdjointPair_M40518
public import P.EventuallyCommonZeroCondition_M35098
public import P.LogNatTripleMulNonneg_M47444

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem sq_mul_log_nonneg (H m : ℕ) : 0 ≤ (m : ℝ) ^ 2 * Real.log (2 * H * m) := by
  apply mul_nonneg (by positivity)
  simpa using log_nat_triple_mul_nonneg 2 H m

theorem unimodular_tuple_estimate {k : ℕ} (E : IntegralUnimodularTuple A k) (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) {e : ℕ} (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1)
    (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.prime_subspace_weight P (PrimeMatrixMethods.differential_dependence_of_paired_bounds E e) (PrimeMatrixMethods.rational_bound_of_scaled_adjoint_pair E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + 90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
  have h := PrimeMatrixMethods.prime_weight_logarithmic_estimate E d hR he s
  have h0 := d.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin e)
  have hs : ∑ v, -d.D (E.z v) = -∑ v, d.D (E.z v) := by simp
  linarith

theorem prime_bound_of_large_constant {C : ℝ} (hC : 90 ≤ C) : d.degree_and_prime_error_bounds C := by
  intro k E e he hR
  have hm := sq_mul_log_nonneg E.H E.arithmetic_compatibility_of_three_comparisons
  refine ⟨?_, fun P => A.prime_subspace_weight P (PrimeMatrixMethods.differential_dependence_of_paired_bounds E e) (PrimeMatrixMethods.rational_bound_of_scaled_adjoint_pair E e), fun P => ENNReal.toReal_nonneg,
    fun s => ?_, fun P E' h => PrimeMatrixMethods.place_weight_pair_bound E d h e⟩
  · have h := PrimeMatrixMethods.prime_weight_logarithmic_estimate E d hR he ∅
    simp only [Finset.sum_empty, add_zero] at h
    nlinarith
  · have h := unimodular_tuple_estimate d E hR he s
    nlinarith

theorem prime_finset_bound_of_large_constant {C : ℝ} (hC : 90 ≤ C) : d.prime_measure_integral_condition C := by
  intro k E
  refine ⟨PrimeMatrixMethods.eventually_common_zero_condition E, PrimeMatrixMethods.common_zero_bound_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => PrimeMatrixMethods.common_zero_quadratic_bound E h hp hp', fun p hp => PrimeMatrixMethods.dist_eq_bilinear_expression E h hp⟩⟩
  have hm := sq_mul_log_nonneg E.H E.arithmetic_compatibility_of_three_comparisons
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | hR
  · have : ∀ P ∈ s, PrimeMatrixMethods.eventually_common_zero_condition E P * Real.log P ≤ 0 := by
      intro P _
      have h1 := PrimeMatrixMethods.integral_lift_estimate E d P
      rw [h0] at h1
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty] at h1
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.log_natCast_nonneg _)
    have := Finset.sum_nonpos this
    rw [h0]; simpa using this
  · have hR1 : 1 ≤ E.arithmetic_compatibility_of_three_comparisons := hR
    calc ∑ P ∈ s, PrimeMatrixMethods.eventually_common_zero_condition E P * Real.log P
        ≤ ∑ P ∈ s, ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons),
            A.prime_subspace_weight P (PrimeMatrixMethods.differential_dependence_of_paired_bounds E (j + 1)) (PrimeMatrixMethods.rational_bound_of_scaled_adjoint_pair E (j + 1)) * Real.log P := by
          apply Finset.sum_le_sum
          intro P _
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (PrimeMatrixMethods.integral_lift_estimate E d P) (Real.log_natCast_nonneg _)
      _ = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ∑ P ∈ s,
            A.prime_subspace_weight P (PrimeMatrixMethods.differential_dependence_of_paired_bounds E (j + 1)) (PrimeMatrixMethods.rational_bound_of_scaled_adjoint_pair E (j + 1)) * Real.log P :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (∑ v, d.D (E.z v) + 90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1 := by
            have := Finset.mem_range.mp hj; omega
          exact unimodular_tuple_estimate d E hR1 hj' s
      _ = 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, d.D (E.z v) + 90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith

end com_125.EquivariantRadialContraction
