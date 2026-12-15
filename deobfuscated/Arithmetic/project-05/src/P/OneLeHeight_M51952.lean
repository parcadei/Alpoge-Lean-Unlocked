module

public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.ExistsBoundedIndexSpanningFamily_M22145
import P.BoundOfDisjointPrimeSupports_M10547
import P.SumLogBlockBoundsLe_M52947
import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace SubspaceDegree
open DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (C : ℝ)

def _root_.Ari_102.finite_prime_weight_1 (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def prime_measure_hypothesis_1 : Prop :=
  ∀ {k} (E : IntegralUnimodularTuple A k) (p : ℤ × ℤ) (ν : LocalDivisorSpaces A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) + ht p * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2) +
        (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average) * ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * finite_prime_weight_1 (𝔓 v) (E.u v p) -
        C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) - d.local_divisor_weight ν (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) ∧
    ∀ v₀, E.exists_factorial_unit_threshold_of_std v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) + ht p * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2) +
        (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average) * (∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * finite_prime_weight_1 (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).mul_volume_ball_le_lintegral_of_circle_average) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) +
        d.leading_derivative_estimate (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v₀) E.arithmetic_compatibility_of_three_comparisons (E.R v₀) (p.2 / p.1) - d.local_divisor_weight ν (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))

private theorem log_two_mul_nat_nonneg_1 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem eventually_prime_finset_condition_2 : ∀ᶠ C in atTop, d.prime_measure_hypothesis_1 C := by
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have height_margin_inequality := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.arithmetic_compatibility_of_three_comparisons : ℝ)) (log_two_mul_nat_nonneg_1 E.arithmetic_compatibility_of_three_comparisons))
  refine ⟨?_, fun v wed_100 h => ?_⟩
  · have sum := PrimeMatrixConstructions.bound_of_disjoint_prime_supports d E ν hc hp hd hν (fun _ => 0) fun _ => PrimeMatrixConstructions.filtration_step_estimate d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [finite_prime_weight_1]
    linarith
  · have sum := PrimeMatrixConstructions.bound_of_disjoint_prime_supports d E ν hc hp hd hν _ fun _ => PrimeMatrixConstructions.row_height_bound d E hp wed_100 h
    rw [PrimeMatrixConstructions.step_log_estimate d (PrimeMatrixConstructions.integral_filtration_at_infty E hp)] at sum
    simp only [finite_prime_weight_1]
    linarith

section coprime_plane_polynomial_conditions
variable {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ}

private theorem abs_matrix_entry_le (v : Fin k) (i j : Fin 2) : |E.exists_factorial_unit_threshold_of_std v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem one_le_height_3 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.exists_factorial_unit_threshold_of_std v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((abs_matrix_entry_le E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem valuation_bound_zero_or_one_le : E.arithmetic_compatibility_of_three_comparisons = 0 ∨ (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons ∧ (1 : ℝ) ≤ E.H := by
  refine E.arithmetic_compatibility_of_three_comparisons.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast one_le_height_3 E v⟩

private theorem abs_affine_le {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem log_abs_coordinate_le (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast PrimeMatrixConstructions.one_le_valuation_max_coordinate hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast one_le_height_3 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    abs_affine_le (abs_matrix_entry_le E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (abs_matrix_entry_le E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem exists_automorphisms_det_ne_zero (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.exists_factorial_unit_threshold_of_std v 0 0 * E.exists_factorial_unit_threshold_of_std w 0 1 - E.exists_factorial_unit_threshold_of_std v 0 1 * E.exists_factorial_unit_threshold_of_std w 0 0 ≠ 0 := fun e => E.exists_uniform_weight_relation h <| by
    simp only [E.cast, cast_int_matrix, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.exists_factorial_unit_threshold_of_std v 0 0 * E.exists_factorial_unit_threshold_of_std w 0 1 - E.exists_factorial_unit_threshold_of_std v 0 1 * E.exists_factorial_unit_threshold_of_std w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := abs_affine_le (abs_matrix_entry_le E v 0 0) (abs_matrix_entry_le E w 0 1) (abs_matrix_entry_le E v 0 1)
      ((abs_neg _).trans_le (abs_matrix_entry_le E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => PrimeMatrixConstructions.dvd_det_of_dvd_linear_forms hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem exists_pairwise_disjoint_prime_sets (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ finite_prime_weight_1 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) y z ≤
        A.local_exponent_sum_sub_correction (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := PrimeMatrixConstructions.exists_pairwise_disjoint_prime_sets (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp)
    (mul_nonneg zero_le_two (log_two_mul_nat_nonneg_1 E.H)) (exists_automorphisms_det_ne_zero E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjoint_span_image_1, mem, prime_density_constant⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← PrimeMatrixConstructions.sum_log_mul_factorization_eq_log all, Finset.sum_union disjoint_span_image_1, finite_prime_weight_1]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (PrimeMatrixConstructions.abs_prime_shift_pairing_le ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [weighted_bound_eq_prime_sum (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v) y z _ all, Finset.sum_union disjoint_span_image_1]
    linarith [mul_le_mul_of_nonneg_right prime_density_constant (mul_nonneg (matrix_norm_nonneg z.exists_maximal_ideal_of_valuation) (matrix_norm_nonneg y.exists_maximal_ideal_of_valuation))]

variable {d C} in
private theorem prime_measure_condition_1.local_divisor_filtration_bound (h : d.prime_measure_condition_1 C) (ν : LocalDivisorSpaces A) :
    -∑ v, d.local_divisor_weight ν (E.z v) - 4 * C * (E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H) + E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons)) ≤
      d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases valuation_bound_zero_or_one_le E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem quadratic_prime_measure_estimate (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2) +
      (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average) * ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ln v := by
  have arithmetic_compatibility_of_three_comparisons : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have inner : t * (E.arithmetic_compatibility_of_three_comparisons - (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ln v := by
    rw [PrimeMatrixConstructions.projection_weight_eq_sum_1 E hp, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (PrimeMatrixConstructions.abs_projection_le_of_bounded (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (PrimeMatrixConstructions.abs_projection_le_of_bounded (PrimeMatrixConstructions.integral_filtration_at_infty E hp))
  have paired_bounds_of_iterate_le := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [Mri_100.centered_norm_sq (show paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.mass)]
  rw [arithmetic_compatibility_of_three_comparisons] at paired_bounds_of_iterate_le range ⊢
  linarith
end coprime_plane_polynomial_conditions

theorem eventually_log_growth_bound : ∀ᶠ C in atTop, d.unimodular_tuple_bound_of_coprime_pair C := by
  obtain ⟨C₁, recursive_weight_bound, h₁⟩ := (d.eventually_prime_measure_condition.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.eventually_prime_finset_condition_2.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := recursive_weight_bound.local_divisor_filtration_bound E (LocalDivisorSpaces.triv A)
  have main := (star E p (LocalDivisorSpaces.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))))
  simp only [finite_prime_weight_1, Finset.sum_empty, mul_zero, Finset.sum_const_zero, log_triv_eq_degree] at low main
  rw [← ht] at height
  rcases valuation_bound_zero_or_one_le E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have h_le_3373 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := Real.log_le_log (by positivity) (by nlinarith)
  have h_le_3768 : Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.arithmetic_compatibility_of_three_comparisons : ℝ)
  linarith [mul_le_mul_of_nonneg_left h_le_3373 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left h_le_3768 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left h_le_3768 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((log_two_mul_nat_nonneg_1 E.arithmetic_compatibility_of_three_comparisons).trans h_le_3768))]

private theorem log_growth_estimate_1 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ prime_measure_bound C k R H := by
  have mem_of_coordinate_extension : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (log_two_mul_nat_nonneg_1 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (log_two_mul_nat_nonneg_1 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [prime_measure_bound, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right mem_of_coordinate_extension (mul_nonneg h₁ X)]

theorem eventually_log_comparison : ∀ᶠ C in atTop, d.prime_measure_condition_4 C := by
  obtain ⟨C₁, recursive_weight_bound, h₁⟩ := (d.eventually_prime_measure_condition.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.eventually_prime_finset_condition_2.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have arithmetic_compatibility_of_three_comparisons : E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  obtain ⟨𝔓, hd, share⟩ := exists_pairwise_disjoint_prime_sets E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ h_le_4752 => hν ℓ h_le_4752 v ((share v).1 ℓ hℓ)
  have low := recursive_weight_bound.local_divisor_filtration_bound E ν
  have err := arithmetic_compatibility_of_three_comparisons ▸ log_growth_estimate_1 h₁ h₂ hC k R E.H
  have h_le_3373 := log_two_mul_nat_nonneg_1 E.H
  have exists_uniform_affine_relation_bound : ∀ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (PrimeMatrixConstructions.size_le_of_bounded_filtration (E.int v)) (PrimeMatrixConstructions.size_le_of_bounded_filtration (PrimeMatrixConstructions.integral_filtration_at_infty E hp)) (matrix_norm_nonneg _) (by positivity)
    rw [hR, arithmetic_compatibility_of_three_comparisons, Nat.cast_mul] at this
    linarith
  have auxiliary_bound_of_induction : ∑ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) ≤
      ∑ v, A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (exists_uniform_affine_relation_bound v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln h_loc_13078 : Fin k → ℝ, (∀ v, 0 ≤ h_loc_13078 v) →
      (∀ v, ht p - h_loc_13078 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ^ 2 - 4 * k * R ^ 2 * ∑ v, h_loc_13078 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2) + (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average) *
          (∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * finite_prime_weight_1 (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ln v) := by
    intro ln h_loc_13078 pos h
    have := quadratic_prime_measure_estimate E hp hR (ht p) (ln := fun v => finite_prime_weight_1 (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => h_loc_13078 v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have h_loc_13078 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ wed_100 h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) h_loc_13078
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have local_exponent_sum_sub_correction := (le_abs_self _).trans (abs_weighted_bound_le_log (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v))
    have err := log_growth_estimate_1 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have mem_of_coordinate_extension : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) h_le_3373
    linarith [mul_le_mul_of_nonneg_right (log_abs_coordinate_le E hc hp v)
        (mul_nonneg (matrix_norm_nonneg (E.z v).exists_maximal_ideal_of_valuation) (matrix_norm_nonneg (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation)),
      mul_le_mul_of_nonneg_left (exists_uniform_affine_relation_bound v) h_le_3373, mul_le_mul_of_nonneg_right mem_of_coordinate_extension X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [IntegralUnimodularTuple.u, wed_100]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, PrimeMatrixConstructions.height_eq_log_den h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using h_loc_13078 v
    have main := inf v₀ wed_100 h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.leading_derivative_estimate (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v₀) (k * R) R = d.leading_derivative_estimate _ _ E.arithmetic_compatibility_of_three_comparisons (E.R v₀) by rw [arithmetic_compatibility_of_three_comparisons, hR]]
    linarith

end SubspaceDegree
end Ari_102
