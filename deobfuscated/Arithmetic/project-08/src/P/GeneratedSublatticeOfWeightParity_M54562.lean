module

public import P.ExistsThresholdForLogBound_M45441
import P.EventuallyCommonZeroCondition_M35098

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} {k : ℕ}
theorem generated_sublattice_of_weight_parity (E : weighted_atlas_transform.Data_1 A.M k) (h : ∀ v, A.type_a_weight_parity_condition (E.z v)) (e : ℕ) : A.GeneratedSublattice (E.map_111 e) :=
  (E.generated_polynomial_filtrations (fun v => (h v).2) e e).2
theorem weight_parity_of_ne_zero (E : weighted_atlas_transform.Data_1 A.M k) (h : ∀ v, A.type_a_weight_parity_condition (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.type_a_weight_parity_condition ((E.h A.mass).exi_113 p) := by
  refine ⟨(E.finite_range_level_models.image (·.exi_113 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [E.binary_monomial_pushforward, E.fiber_eq_map_binary_monomial_1 _ hp]
  exact generated_sublattice_map_2 _ (E.generated_polynomial_filtrations (fun v => (h v).2) _ _).1
theorem weight_parity_transform (E : weighted_atlas_transform.Data_1 A.M k) (h : ∀ v, A.type_a_weight_parity_condition (E.z v)) (p : ℚ × ℚ) : A.type_a_weight_parity_condition (E.exi_113 p) := by
  by_cases hp : E.uniform_polynomial_criterion p
  · exact E.fiber_value_eq_of_criterion hp ▸ weight_parity_of_ne_zero E h hp.1
  · rw [weighted_atlas_transform.Data_1.exi_113, dite_eq_right hp]
    exact type_a_weight_parity_condition.exists_bounded_local_ideal_expansion
theorem IntegralUnimodularTuple.exists_valuation_ring_specialization (E : IntegralUnimodularTuple A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.exists_factorial_unit_threshold_of_std v 0 0 * E.exists_factorial_unit_threshold_of_std w 0 1 - E.exists_factorial_unit_threshold_of_std v 0 1 * E.exists_factorial_unit_threshold_of_std w 0 0) :
    ∃ E', E.IsValuationRingSpecialization P E' := by
  refine ⟨⟨fun v => cast_int_matrix _ (E.exists_factorial_unit_threshold_of_std v), fun v => ?_, fun v w hvw e => h hvw ?_, fun v => A.map_105 P (E.z v), E.R,
    fun v => bounded_filtration_map_residue P (E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [← Int.cast_det, E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (prime_field_alg_closure P)]
    push_cast
    exact sub_eq_zero.2 e
theorem reduction_filtration_le (E : IntegralUnimodularTuple A k) (P : Nat.Primes) (E' : weighted_atlas_transform.Data_1 (A.res P).M k) (h : E.IsValuationRingSpecialization P E') (e : ℕ) :
    A.red P (E.map_111 e) ≤ E'.map_111 e := PrimeMatrixMethods.reduction_filtration_le E h e
end DenseRationalPlaceSystem

namespace SubspaceDegree
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (C : ℝ)

def prime_measure_condition_1 : Prop := ∀ {k} (E : IntegralUnimodularTuple A k) (ν : LocalDivisorSpaces A) (e : ℕ), 2 * E.arithmetic_compatibility_of_three_comparisons ≤ e →
  ∑ v, -d.local_divisor_weight ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.local_divisor_weight_1 ν (E.map_111 e)
def degree_and_prime_error_bounds : Prop := ∀ {k} (E : IntegralUnimodularTuple A k) (e : ℕ), e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1 → 1 ≤ E.arithmetic_compatibility_of_three_comparisons →
  ∑ v, -d.D (E.z v) - C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ d.deg (E.map_111 e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) ∧
    ∀ P (E' : weighted_atlas_transform.Data_1 (A.res P).M k), E.IsValuationRingSpecialization P E' → Fin_101.eta_100 (E'.map_111 e) - Fin_101.eta_100 (E.map_111 e) ≤ δ P

private theorem log_bound_mono_3 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem eventually_prime_measure_condition : ∀ᶠ C in atTop, d.prime_measure_condition_1 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [PrimeMatrixMethods.local_divisor_weight_lower_bound E d ν he, log_bound_mono_3 hC E.H e]

private theorem unimodular_tuple_estimate {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : IntegralUnimodularTuple A k) (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) {e : ℕ}
    (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.prime_subspace_weight P (PrimeMatrixMethods.differential_dependence_of_paired_bounds E e) (PrimeMatrixMethods.rational_bound_of_scaled_adjoint_pair E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
  have law := PrimeMatrixMethods.prime_weight_logarithmic_estimate E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (generated_sublattice_of_weight_parity E.toData_1 E.fin e), log_bound_mono_3 hC E.H E.arithmetic_compatibility_of_three_comparisons]

theorem eventually_prime_finset_condition : ∀ᶠ C in atTop, d.degree_and_prime_error_bounds C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.prime_subspace_weight P (PrimeMatrixMethods.differential_dependence_of_paired_bounds E e) (PrimeMatrixMethods.rational_bound_of_scaled_adjoint_pair E e), fun _ => ENNReal.toReal_nonneg,
    d.unimodular_tuple_estimate hC E hR he, fun P E' h => PrimeMatrixMethods.place_weight_pair_bound E d h e⟩
  have law := PrimeMatrixMethods.prime_weight_logarithmic_estimate E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [log_bound_mono_3 hC E.H E.arithmetic_compatibility_of_three_comparisons]

theorem eventually_prime_bound : ∀ᶠ C in atTop, d.prime_measure_integral_condition C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨PrimeMatrixMethods.eventually_common_zero_condition E, PrimeMatrixMethods.common_zero_bound_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => PrimeMatrixMethods.common_zero_quadratic_bound E h hp hp', fun p hp => PrimeMatrixMethods.dist_eq_bilinear_expression E h hp⟩⟩
  have theta_addition_condition_of_plane_curve := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (PrimeMatrixMethods.integral_lift_estimate E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at theta_addition_condition_of_plane_curve
  rw [Finset.sum_comm] at theta_addition_condition_of_plane_curve
  refine theta_addition_condition_of_plane_curve.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.unimodular_tuple_estimate hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end SubspaceDegree
end Ari_102
