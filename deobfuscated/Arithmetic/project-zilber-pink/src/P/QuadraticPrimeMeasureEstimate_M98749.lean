module

public import P.ExistsAutomorphismsDetNeZero_M44465
public import P.EtaleSolutionProductRatio_M96269

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ}

theorem exists_prime_divisible_values_log_bound (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ finite_prime_weight_1 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) y z ≤
        A.local_exponent_sum_sub_correction (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by
  obtain ⟨𝔓, 𝔔, hd, h⟩ := PrimeMatrixConstructions.exists_pairwise_disjoint_prime_sets (u := fun v => E.u v p)
    (fun v => PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v) (mul_nonneg (by norm_num) (log_two_mul_nat_nonneg E.H))
    (exists_automorphisms_det_ne_zero E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hiff, hQ⟩ := h v
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  have hu := PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := PrimeMatrixConstructions.sum_log_mul_factorization_eq_log hs
    rw [Finset.sum_union hPQ] at this
    unfold finite_prime_weight_1
    linarith
  · rw [DenseRationalPlaceSystem.weighted_bound_eq_prime_sum hu y z _ hs, Finset.sum_union hPQ]
    have hQ' : -∑ ℓ ∈ 𝔔 v, A.prime_shift_pairing ℓ (E.u v p) y z ≤
        (∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ) * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro ℓ _
      have h1 := PrimeMatrixConstructions.abs_prime_shift_pairing_le ℓ (E.u v p) y z
      have h2 := neg_le_abs (A.prime_shift_pairing ℓ (E.u v p) y z)
      linarith
    have hnn : 0 ≤ isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation := mul_nonneg dist_nonneg dist_nonneg
    have := mul_le_mul_of_nonneg_right hQ hnn
    linarith

theorem total_weight_eq_mul_of_constant {R : ℕ} (hR : ∀ v, E.R v = R) : E.arithmetic_compatibility_of_three_comparisons = k * R := by
  simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]

theorem quadratic_prime_measure_estimate (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2) +
      (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average) * ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ln v := by
  have h_mem_2130 := Mri_100.centered_norm_sq ((Fin_101.weight_integral_eq_double_sum (M := A.M)).trans A.mass) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))
  have h_loc_21451 := PrimeMatrixConstructions.projection_weight_eq_sum_1 E hp
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by exact_mod_cast total_weight_eq_mul_of_constant E hR
  have h_loc_19406 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = ∑ v, (E.R v : ℝ) := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average ∧ (E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average ≤ 2 * R := by
    intro v
    have := PrimeMatrixConstructions.abs_projection_le_of_bounded (E.int v)
    rw [abs_le, hR v] at this
    obtain ⟨h1, h2⟩ := this
    rw [hR v]
    constructor <;> linarith
  have hb : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) + (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average ∧ (E.arithmetic_compatibility_of_three_comparisons : ℝ) + (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := by
    have := PrimeMatrixConstructions.abs_projection_le_of_bounded (PrimeMatrixConstructions.integral_filtration_at_infty E hp)
    rw [abs_le] at this
    obtain ⟨h1, h2⟩ := this
    constructor <;> linarith
  have hsa : ∑ v, ((E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) = E.arithmetic_compatibility_of_three_comparisons - (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [Finset.sum_sub_distrib, h_loc_21451, h_loc_19406]
  have hX : ∑ v, ((E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * (t - δ v) ≤ ∑ v, ((E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ln v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (ha v).1
  have hX' : ∑ v, ((E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * (t - δ v) =
      t * (E.arithmetic_compatibility_of_three_comparisons - (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average) - ∑ v, ((E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * δ v := by
    rw [← hsa, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hX'] at hX
  have h_mem_1528 : 0 ≤ ∑ v, ((E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * δ v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  have e1 := mul_le_mul_of_nonneg_left hX hb.1
  have e2 := mul_le_mul hb.2 hY h_mem_1528 (by positivity)
  have spe_100 : (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v := by rw [h_loc_4634]; ring
  rw [h_mem_2130]
  nlinarith

end com_125.EquivariantRadialContraction
