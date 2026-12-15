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
  classical
  have compact_chart_density_gluing := d.sum_log_prime_weight_le ν (binary_monomial_row p (j + 1)) (generated_sublattice_of_weight_parity _ E.fin (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := local_divisor_weight_of_coprime d ν hc (generated_sublattice_of_weight_parity _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (binary_monomial_subspace_mass_bound ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, auxiliary_space_linear_form E hp, filtration_step_of_comparison E hp] at compact_chart_density_gluing
  simp only [filtration_step_of_comparison E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * padicValInt ℓ (E.u v p) * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem bound_of_disjoint_prime_supports (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.arithmetic_compatibility_of_three_comparisons, d.compact_chart_density_gluing (E.map_111 (j + 1)) (binary_monomial_row p (j + 1)) ≤
      j * ht p * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) + V j + 3 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1)) :
    d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) + ht p * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2) +
      (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average) * ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), V j -
      d.local_divisor_weight ν (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) := by
  have int := integral_filtration_at_infty E hp
  set y := E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)
  set L := ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.local_subspace_mass ℓ (y.step (E.arithmetic_compatibility_of_three_comparisons - j))
    ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ((d.local_divisor_weight_1 ν (E.map_111 (j + 1)) - d.local_divisor_weight_1 ν (E.map_111 j)) +
      ht p * (Fin_101.eta_100 (E.map_111 j) - j * Fin_101.eta_100 (y.step (E.arithmetic_compatibility_of_three_comparisons - j))) + Fin_101.eta_100 (y.step (E.arithmetic_compatibility_of_three_comparisons - j)) * L -
      5 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1)) ≤ ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (b j + V j + d.local_divisor_weight_1 ν (y.step (E.arithmetic_compatibility_of_three_comparisons - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [witt_level_representation_bound d E ν hc hp hd hν j, hV j hj, integral_bound_mono_1 (show 2 * j + 1 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons + 1 by omega)]
  have auxiliary_bound_of_induction : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [prime_shift_pairing, local_mass_eq_sum_steps ℓ int _ ((A.pl ℓ).filtration_projection_properties _ 0).2.1, ← Finset.mul_sum,
      sum_integer_interval_eq_range _ fun a => A.local_subspace_mass ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), d.local_divisor_weight_1 ν (y.step (E.arithmetic_compatibility_of_three_comparisons - j)) = -d.local_divisor_weight ν y := by
    rw [d.divisor_weight_eq_neg_sum ν (weight_parity_transform _ E.fin _) int, neg_neg, sum_integer_interval_eq_range _ fun a => d.local_divisor_weight_1 ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * scaled_observable_preserves_invariant_tensors _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.local_divisor_weight_1 ν (E.map_111 j), int_102.Sub.sub_eq_of_is_empty (E.map_111 0) ⊥, d.local_divisor_weight_bot,
    valuation_square_difference_bound E hp, shifted_step_sum_eq int, auxiliary_bound_of_induction, height, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at steps
  linarith [sum_log_bounds_le E.arithmetic_compatibility_of_three_comparisons]

theorem filtration_step_estimate (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) {j : ℕ} (hj : j < 2 * E.arithmetic_compatibility_of_three_comparisons) :
    d.compact_chart_density_gluing (E.map_111 (j + 1)) (binary_monomial_row p (j + 1)) ≤
      j * ht p * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) + 0 + 3 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) := by
  have compact_chart_density_gluing := subspace_degree_succ_bound d hc (generated_sublattice_of_weight_parity _ E.fin (j + 1))
  rw [filtration_step_of_comparison E hp] at compact_chart_density_gluing
  linarith [integral_bound_mono_1 (show j + 2 ≤ 4 * E.arithmetic_compatibility_of_three_comparisons + 1 by omega), reciprocal_integral_bound_nonneg (4 * E.arithmetic_compatibility_of_three_comparisons + 1)]

theorem row_height_bound (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) {v : Fin k} (wed_100 : E.exists_factorial_unit_threshold_of_std v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.arithmetic_compatibility_of_three_comparisons) :
    d.compact_chart_density_gluing (E.map_111 (j + 1)) (binary_monomial_row p (j + 1)) ≤ j * ht p * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) +
      (d.finite_support_mul_log_norm (odd_block_subobject (E.z v) (E.R v)) (rational_row_matrix (p.2 / p.1) (E.R v)) ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) -
        Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [IntegralUnimodularTuple.u, wed_100] using coordinate_ne_zero_of_polynomial_criterion E hp v
  have range : E.R v ≤ E.arithmetic_compatibility_of_three_comparisons := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have compact_chart_density_gluing := degree_bound_of_step_span d h₀ h (E.fin v) (E.int v) (generated_sublattice_of_weight_parity _ E.fin (j + 1)) (degree_filtration_le_step_sum E wed_100 _)
  rw [filtration_step_of_comparison E hp] at compact_chart_density_gluing
  linarith [integral_bound_mono_1 (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.arithmetic_compatibility_of_three_comparisons + 1 by omega)]

theorem step_log_estimate {y : A.M.F} {R' : ℕ} (hy : is_bounded_integral_filtration y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.finite_support_mul_log_norm (odd_block_subobject z R) (rational_row_matrix x R) (y.step (R' - j)) -
      Fin_101.eta_100 (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.leading_derivative_estimate y z R' R x - (R' + y.mul_volume_ball_le_lintegral_of_circle_average) * ((R - z.mul_volume_ball_le_lintegral_of_circle_average) * Real.log |(x : ℝ)|) := by
  rw [SubspaceDegree.leading_derivative_estimate, sum_integer_interval_eq_range _ fun a => d.finite_support_mul_log_norm (odd_block_subobject z R) (rational_row_matrix x R) (y.step a) -
    Fin_101.eta_100 (y.step a) * (z.mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, shifted_step_sum_eq hy]
  ring

end PrimeMatrixConstructions
end Ari_102
