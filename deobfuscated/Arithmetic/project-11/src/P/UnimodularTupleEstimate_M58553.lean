import P.ExistsThresholdForLogBound_M45441
import P.MaskedCoefficientBot_M86432
import P.BinaryEntropyLeCauchyBound_M36161
import P.HasSumLogPrimeMulValuation_M39212
import P.GeneratedSublatticeOfWeightParity_M54562
import P.EventuallyCommonZeroCondition_M35098
import P.CompactChartDensityGluing_M24585

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
open Ari_102
open MetricCone Had_100
namespace SubspaceDegree
open Ari_102.SubspaceDegree
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {y z : A.M.F} {δ R : ℝ}
theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_measure_bound_of_le {C : ℝ} (hC : (3 + 4 *
    √integral_constant) * Real.pi ≤ C) :
    d.prime_measure_entropy_condition C := by
  intro x δ θ hδ a hx
  have fin : A.type_a_weight_parity_condition (((A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a) := by
    refine ⟨Mri_100.finite_step_range _ θ hδ a, fun b => ?_⟩
    rw [Mri_100.truncated_filtration_step]
    split_ifs
    exacts [generated_sublattice_top_1, generated_sublattice_of_mem ⟨x, _, hx, rfl⟩, generated_sublattice_bot_1]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.place_norm_nonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).modular_transition δ θ hδ).prime_weight_bound_of_uniform_estimate a).step b) ≤
      (3 + 4 * √integral_constant) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [Mri_100.truncated_filtration_step]
    split_ifs
    · rw [d.degree_top_1, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toNormalizedMeasureAction.eventually_bounded_matrix_ratio hx]
      refine binary_entropy_le_cauchy_bound x.place_norm_nonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degree_bound_of_coordinates_mem, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_step_of_parity fin).neg
      ((integrable_scaled_cauchy_kernel hs).const_mul _) bound
  rw [integral_const_mul, integral_scaled_cauchy_kernel hs] at le
  rw [D, ← integral_neg, (A.toNormalizedMeasureAction.eventual_residue_invariants hx).2]
  exact le.trans (by nlinarith)
theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.measure_bound_of_large_constant {C : ℝ} (hC : 96 ≤
    C) : d.measure_bound_condition C := by
  intro y z δ R hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have h := d.weighted_prime_sum_estimate hδ hR exists_map_of_commuting_action finite_of_separating_valuations hy hz d.deg d.degree_bound_of_coordinates_mem d.degree_top_1 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.generated_sup_and_bound hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [profile_distance, D]
  linarith

end SubspaceDegree
namespace SubspaceDegree
open Ari_102.SubspaceDegree
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

private theorem log_bound_mono_3 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_measure_of_ninety_le {C : ℝ} (hC : 90 ≤
    C) : d.prime_measure_condition_1 C := by
  intro k E ν e he
  linarith [PrimeMatrixMethods.local_divisor_weight_lower_bound E d ν he, log_bound_mono_3 hC E.H e]

private theorem unimodular_tuple_estimate {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : IntegralUnimodularTuple A k) (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) {e : ℕ}
    (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.prime_subspace_weight P (PrimeMatrixMethods.differential_dependence_of_paired_bounds E e) (PrimeMatrixMethods.rational_bound_of_scaled_adjoint_pair E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
  have law := PrimeMatrixMethods.prime_weight_logarithmic_estimate E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (generated_sublattice_of_weight_parity E.toData_1 E.fin e), log_bound_mono_3 hC E.H E.arithmetic_compatibility_of_three_comparisons]

theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_measure_bound_of_large_constant {C : ℝ} (hC : 90 ≤
    C) : d.degree_and_prime_error_bounds C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.prime_subspace_weight P (PrimeMatrixMethods.differential_dependence_of_paired_bounds E e) (PrimeMatrixMethods.rational_bound_of_scaled_adjoint_pair E e),
      fun _ => ENNReal.toReal_nonneg,
    (unimodular_tuple_estimate d) hC E hR he, fun P E' h => PrimeMatrixMethods.place_weight_pair_bound E d h e⟩
  have law := PrimeMatrixMethods.prime_weight_logarithmic_estimate E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [log_bound_mono_3 hC E.H E.arithmetic_compatibility_of_three_comparisons]

theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_finset_bound_of_ninety_le {C : ℝ} (hC : 90 ≤ C) :
    d.prime_measure_integral_condition C := by
  intro k E
  refine ⟨PrimeMatrixMethods.eventually_common_zero_condition E, PrimeMatrixMethods.common_zero_bound_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => PrimeMatrixMethods.common_zero_quadratic_bound E h hp hp',
        fun p hp => PrimeMatrixMethods.dist_eq_bilinear_expression E h hp⟩⟩
  have theta_addition_condition_of_plane_curve := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (PrimeMatrixMethods.integral_lift_estimate E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at theta_addition_condition_of_plane_curve
  rw [Finset.sum_comm] at theta_addition_condition_of_plane_curve
  refine theta_addition_condition_of_plane_curve.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      (unimodular_tuple_estimate d) hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end SubspaceDegree
end ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
