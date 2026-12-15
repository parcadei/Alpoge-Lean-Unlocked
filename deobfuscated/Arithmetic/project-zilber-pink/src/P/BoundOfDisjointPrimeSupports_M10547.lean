module
public import P.GeneratedLatticeAuxiliarySpace_M38399
public import P.SumLogBoundsLe_M70478

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone
namespace PrimeMatrixConstructions
open DenseRationalPlaceSystem weighted_atlas_transform
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ} (ν : LocalDivisorSpaces A) {𝔓 : Fin k → Finset Nat.Primes}

theorem witt_level_representation_bound (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.local_divisor_weight_1 ν (E.map_111 (j + 1)) - d.local_divisor_weight_1 ν (E.map_111 j) + Fin_101.eta_100 (E.map_111 j) * ht p - 2 * scaled_observable_preserves_invariant_tensors (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_subspace_mass ℓ ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j))
        ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.compact_chart_density_gluing (E.map_111 (j + 1)) (binary_monomial_row p (j + 1)) ≤ d.local_divisor_weight_1 ν ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  have hw := DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin
  have hvol := d.sum_log_prime_weight_le ν (binary_monomial_row p (j + 1)) (hw (j + 1)) _
    ((Finset.disjoint_biUnion_left Finset.univ _ _).2 fun v _ => hν v)
  rw [auxiliary_space_linear_form E hp j, filtration_step_of_comparison E hp j, Finset.sum_biUnion fun v _ w _ hvw => hd hvw] at hvol
  have hτ : (∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) - ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_subspace_mass ℓ ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step
        (E.arithmetic_compatibility_of_three_comparisons - j)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.prime_subspace_weight ℓ (binary_monomial_row p (j + 1)) (E.map_111 (j + 1)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun ℓ _ => ?_
    have h := filtration_step_of_comparison E hp j ▸ binary_monomial_subspace_mass_bound ℓ E d hp v (j + 1)
    nlinarith [Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)]
  linarith [local_divisor_weight_of_coprime d ν hc (hw j)]

theorem bound_of_disjoint_prime_supports (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.arithmetic_compatibility_of_three_comparisons, d.compact_chart_density_gluing (E.map_111 (j + 1)) (binary_monomial_row p (j + 1)) ≤
      j * ht p * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) + V j + 3 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1)) :
    d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) + ht p * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2) +
      (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average) * ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), V j -
      d.local_divisor_weight ν (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) := by
  set G := ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ
  set B : ℕ → ℝ := fun j => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_subspace_mass ℓ ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j))
    ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v))
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)) => show d.local_divisor_weight_1 ν (E.map_111 (j + 1)) -
      d.local_divisor_weight_1 ν (E.map_111 j) + ht p * (Fin_101.eta_100 (E.map_111 j) - j * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j))) +
      G * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) - B j - V j - 5 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) ≤
        d.local_divisor_weight_1 ν ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) by
    have hj := Finset.mem_range.1 hj
    linarith [witt_level_representation_bound d E ν hc hp hd hν j, hV j hj, integral_bound_mono_1 (show 2 * j + 1 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons + 1 by omega)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => d.local_divisor_weight_1 ν (E.map_111 j)), ← Finset.sum_sub_distrib,
    valuation_square_difference_bound E hp, shifted_step_sum_eq (integral_filtration_at_infty E hp), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hD := d.divisor_weight_eq_neg_sum ν (DenseRationalPlaceSystem.weight_parity_transform E.toData_1 E.fin (eventually_bounded_family_relation_of_mem_adjoin p)) (integral_filtration_at_infty E hp)
  rw [sum_integer_interval_eq_range E.arithmetic_compatibility_of_three_comparisons (fun a => d.local_divisor_weight_1 ν ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step a))] at hD
  have h0 : d.local_divisor_weight_1 ν (E.map_111 0) = 0 := (congrArg _ (int_102.Sub.sub_eq_of_is_empty (E.map_111 0) ⊥)).trans (d.local_divisor_weight_bot ν)
  have hB : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), B j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_comm).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [← Finset.mul_sum, DenseRationalPlaceSystem.prime_shift_pairing, DenseRationalPlaceSystem.local_mass_eq_sum_steps ℓ (integral_filtration_at_infty E hp) _ ((A.pl ℓ).filtration_projection_properties _ (E.z v)).2.1,
      sum_integer_interval_eq_range E.arithmetic_compatibility_of_three_comparisons (fun a => A.local_subspace_mass ℓ ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step a) _)]
  have hm := sum_log_bounds_le E.arithmetic_compatibility_of_three_comparisons
  push_cast at hm hsum
  linarith

theorem filtration_step_estimate (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) {j : ℕ} (hj : j < 2 * E.arithmetic_compatibility_of_three_comparisons) :
    d.compact_chart_density_gluing (E.map_111 (j + 1)) (binary_monomial_row p (j + 1)) ≤
      j * ht p * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) + 0 + 3 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) := by
  have h := subspace_degree_succ_bound d hc (DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin (j + 1))
  rw [filtration_step_of_comparison E hp j] at h
  linarith [integral_bound_mono_1 (show j + 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons + 1 by omega), reciprocal_integral_bound_nonneg (j + 2)]

theorem row_height_bound (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) {v : Fin k} (wed_100 : E.exists_factorial_unit_threshold_of_std v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.arithmetic_compatibility_of_three_comparisons) :
    d.compact_chart_density_gluing (E.map_111 (j + 1)) (binary_monomial_row p (j + 1)) ≤ j * ht p * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) +
      (d.finite_support_mul_log_norm (odd_block_subobject (E.z v) (E.R v)) (rational_row_matrix (p.2 / p.1) (E.R v)) ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) -
        Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [IntegralUnimodularTuple.u, wed_100] using coordinate_ne_zero_of_polynomial_criterion E hp v
  have hle := degree_bound_of_step_span d h₀ h (E.fin v) (E.int v)
    (DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin (j + 1)) (degree_filtration_le_step_sum E wed_100 (j + 1))
  rw [filtration_step_of_comparison E hp j] at hle
  have hR : E.R v ≤ E.arithmetic_compatibility_of_three_comparisons := Finset.single_le_sum (fun w _ => Nat.zero_le (E.R w)) (Finset.mem_univ v)
  linarith [integral_bound_mono_1 (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.arithmetic_compatibility_of_three_comparisons + 1 by omega)]

theorem step_log_estimate {y : A.M.F} {R' : ℕ} (hy : is_bounded_integral_filtration y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.finite_support_mul_log_norm (odd_block_subobject z R) (rational_row_matrix x R) (y.step (R' - j)) -
      Fin_101.eta_100 (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.leading_derivative_estimate y z R' R x - (R' + y.mul_volume_ball_le_lintegral_of_circle_average) * ((R - z.mul_volume_ball_le_lintegral_of_circle_average) * Real.log |(x : ℝ)|) := by
  rw [SubspaceDegree.leading_derivative_estimate, sum_integer_interval_eq_range R' (fun a => d.finite_support_mul_log_norm (odd_block_subobject z R) (rational_row_matrix x R) (y.step a) -
      Fin_101.eta_100 (y.step a) * (z.mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x : ℝ)|)), ← shifted_step_sum_eq hy, Finset.sum_mul,
    eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end PrimeMatrixConstructions
end Ari_102
