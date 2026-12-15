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
  filter_upwards [eventually_ge_atTop 200] with C hC
  intro k E p ν 𝔓 hc hp hd hν
  have hm := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (sq_nonneg (E.arithmetic_compatibility_of_three_comparisons : ℝ)) (log_two_mul_nat_nonneg_1 E.arithmetic_compatibility_of_three_comparisons))
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := PrimeMatrixConstructions.bound_of_disjoint_prime_supports d E ν hc hp hd hν (fun _ => 0)
      fun j hj => PrimeMatrixConstructions.filtration_step_estimate d E hc hp hj
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold finite_prime_weight_1
    linarith
  · have h := PrimeMatrixConstructions.bound_of_disjoint_prime_supports d E ν hc hp hd hν _
      fun j hj => PrimeMatrixConstructions.row_height_bound d E hp hv₀ hlt hj
    rw [PrimeMatrixConstructions.step_log_estimate d (PrimeMatrixConstructions.integral_filtration_at_infty E hp)] at h
    unfold finite_prime_weight_1
    linarith

section coprime_plane_polynomial_conditions
variable {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ}

private theorem abs_matrix_entry_le (v : Fin k) (i j : Fin 2) : |E.exists_factorial_unit_threshold_of_std v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exists_factorial_unit_threshold_of_std v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

private theorem valuation_bound_zero_or_one_le : E.arithmetic_compatibility_of_three_comparisons = 0 ∨ (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons ∧ (1 : ℝ) ≤ E.H := by
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h | h
  · exact Or.inl h
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := E.R) h.ne'
  refine Or.inr ⟨by exact_mod_cast h, Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun hH => ?_)⟩
  have h0 : ∀ i j, E.exists_factorial_unit_threshold_of_std v i j = 0 := fun i j =>
    abs_nonpos_iff.mp (by have := abs_matrix_entry_le E v i j; omega)
  simpa [Matrix.det_fin_two, h0] using E.one v

private theorem abs_affine_le {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg e]

private theorem log_abs_coordinate_le (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  set N := max p.1.natAbs p.2.natAbs with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast PrimeMatrixConstructions.one_le_valuation_max_coordinate hc
  have h1 : |p.1| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  have h2 : |p.2| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
  have hb : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * N := by
    exact_mod_cast abs_affine_le (abs_matrix_entry_le E v 0 0) h1 (abs_matrix_entry_le E v 0 1) h2
  have hu : (1 : ℝ) ≤ |(E.u v p : ℝ)| := by
    exact_mod_cast Int.one_le_abs (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v)
  have hH : (0 : ℝ) < 2 * E.H := by nlinarith
  calc Real.log |(E.u v p : ℝ)| ≤ Real.log (2 * E.H * N) := Real.log_le_log (by linarith) hb
    _ = ht p + Real.log (2 * E.H) := by
        rw [Real.log_mul hH.ne' (by positivity), ht, ← hN, add_comm]

private theorem exists_automorphisms_det_ne_zero (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  set D := E.exists_factorial_unit_threshold_of_std v 0 0 * E.exists_factorial_unit_threshold_of_std w 0 1 - E.exists_factorial_unit_threshold_of_std v 0 1 * E.exists_factorial_unit_threshold_of_std w 0 0
  have hD : D ≠ 0 := fun h0 => E.exists_uniform_weight_relation hvw (by
    rw [E.cast v, E.cast w]
    simp only [cast_int_matrix, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.mp h0)
  refine ⟨D, hD, ?_, fun m wed_100 hw => PrimeMatrixConstructions.dvd_det_of_dvd_linear_forms hc wed_100 hw⟩
  have hb : |D| ≤ 2 * (E.H : ℤ) * E.H := by
    have := abs_affine_le (abs_matrix_entry_le E v 0 0) (abs_matrix_entry_le E w 0 1)
      (by rw [abs_neg]; exact abs_matrix_entry_le E v 0 1) (abs_matrix_entry_le E w 0 0)
    rwa [neg_mul, ← sub_eq_add_neg] at this
  have h_loc_19016 : |(D : ℝ)| ≤ (2 * E.H) ^ 2 := by
    have : |(D : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by exact_mod_cast hb
    nlinarith [sq_nonneg (E.H : ℝ)]
  calc Real.log |(D : ℝ)| ≤ Real.log ((2 * E.H) ^ 2) :=
        Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hD)) h_loc_19016
    _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num

end coprime_plane_polynomial_conditions

variable {d C} in
private theorem prime_measure_condition_1.local_divisor_filtration_bound (h : d.prime_measure_condition_1 C) {k : ℕ} (E : IntegralUnimodularTuple A k) (ν : LocalDivisorSpaces A) :
    -∑ v, d.local_divisor_weight ν (E.z v) - 4 * C * (E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H) + E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons)) ≤
      d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) := by
  refine le_trans (le_of_eq ?_) (h E ν (2 * E.arithmetic_compatibility_of_three_comparisons) le_rfl)
  rw [Finset.sum_neg_distrib]; push_cast
  rcases valuation_bound_zero_or_one_le E with h0 | ⟨hR, hH⟩
  · simp [h0]
  · rw [Real.log_mul (x := 2 * (E.H : ℝ)) (y := 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) (by positivity) (by positivity)]
    ring

theorem eventually_log_growth_bound : ∀ᶠ C in atTop, d.unimodular_tuple_bound_of_coprime_pair C := by
  obtain ⟨C₁, hC₁, hg⟩ := ((eventually_ge_atTop 0).and d.eventually_prime_measure_condition).exists
  obtain ⟨C₂, hC₂, hpe⟩ := ((eventually_ge_atTop 0).and d.eventually_prime_finset_condition_2).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC
  intro k E p hc hp
  have h₁ := hg.local_divisor_filtration_bound E (LocalDivisorSpaces.triv A)
  have h₂ := (hpe E p (LocalDivisorSpaces.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) fun _ => Finset.disjoint_empty_left _).1
  simp only [finite_prime_weight_1, Finset.sum_empty, mul_zero, Finset.sum_const_zero, d.log_triv_eq_degree,
    d.trivial_divisor_degree] at h₁ h₂
  have hn : 0 ≤ ht p * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 :=
    mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)
  have hL : 4 * C₁ * (E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H) + E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons)) +
      C₂ * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤ C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
    rcases valuation_bound_zero_or_one_le E with h0 | ⟨hR, hH⟩
    · simp [h0]
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.H : ℝ) ≤ 2 * E.H * E.arithmetic_compatibility_of_three_comparisons)
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ 2 * E.H * E.arithmetic_compatibility_of_three_comparisons)
    have := log_two_mul_nat_nonneg_1 E.arithmetic_compatibility_of_three_comparisons
    calc _ ≤ 4 * C₁ * (E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) +
            E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) +
          C₂ * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by gcongr
      _ = (8 * C₁ + C₂) * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by ring
      _ ≤ _ := by gcongr; exact Real.log_nonneg (by nlinarith)
  nlinarith

private theorem exists_pairwise_disjoint_prime_sets {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ finite_prime_weight_1 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) y z ≤
        A.local_exponent_sum_sub_correction (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by
  have hu := PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    PrimeMatrixConstructions.exists_pairwise_disjoint_prime_sets hu (mul_nonneg zero_le_two (log_two_mul_nat_nonneg_1 E.H)) (exists_automorphisms_det_ne_zero E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, height_ratio_le, hQ⟩ := h v
  have hs (ℓ : Nat.Primes) (hℓ : ((ℓ : ℕ) : ℤ) ∣ E.u v p) : ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    Finset.mem_union.2 ((height_ratio_le ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (height_ratio_le ℓ).2 (Or.inl hℓ), ?_, fun y z => ?_⟩
  · have := PrimeMatrixConstructions.sum_log_mul_factorization_eq_log hs
    rw [Finset.sum_union hPQ] at this
    unfold finite_prime_weight_1
    linarith
  · rw [DenseRationalPlaceSystem.weighted_bound_eq_prime_sum (hu v) y z _ hs, Finset.sum_union hPQ]
    have : ∑ ℓ ∈ 𝔔 v, -A.prime_shift_pairing ℓ (E.u v p) y z ≤
        ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ * (isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) :=
      Finset.sum_le_sum fun ℓ _ => (neg_le_abs _).trans (PrimeMatrixConstructions.abs_prime_shift_pairing_le ℓ _ y z)
    rw [← Finset.sum_mul, Finset.sum_neg_distrib] at this
    nlinarith [mul_le_mul_of_nonneg_right hQ
      (mul_nonneg dist_nonneg dist_nonneg : 0 ≤ isi_100 z.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation)]

private theorem quadratic_prime_measure_estimate {k R : ℕ} (t : ℝ) (mv : Fin k → ℝ) (h_cont_63 : ∀ v, |mv v| ≤ R) (m : ℝ) (hm : m = ∑ v, mv v)
    (hm' : |m| ≤ (k : ℝ) * R) (ln δ : Fin k → ℝ) (hδ : ∀ v, 0 ≤ δ v) (hln : ∀ v, t - δ v ≤ ln v) :
    t * (((k : ℝ) * R) ^ 2 - m ^ 2) - 4 * k * R ^ 2 * ∑ v, δ v ≤
      ((k : ℝ) * R + m) * ∑ v, ((R : ℝ) - mv v) * ln v := by
  have hsum : t * ((k : ℝ) * R - m) - 2 * R * ∑ v, δ v ≤
      ∑ v, ((R : ℝ) - mv v) * ln v := by
    calc _ = ∑ v, (((R : ℝ) - mv v) * t - 2 * R * δ v) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hm]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
          obtain ⟨h1, h2⟩ := abs_le.1 (h_cont_63 v)
          nlinarith [mul_le_mul_of_nonneg_left (hln v) (by linarith : (0 : ℝ) ≤ R - mv v),
            mul_le_mul_of_nonneg_right (by linarith : (R : ℝ) - mv v ≤ 2 * R) (hδ v)]
  obtain ⟨h1, h2⟩ := abs_le.1 hm'
  have h_mem_15 : 0 ≤ 2 * (R : ℝ) * ∑ v, δ v :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hδ v)
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ k * R + m),
    mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) * R + m ≤ 2 * (k * R)) h_mem_15]

private theorem log_growth_estimate_1 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * (((k : ℝ) * R) ^ 2 * Real.log (2 * H) + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
        C₂ * ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) + 10 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) ≤
      prime_measure_bound C k R H ∧ Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤ prime_measure_bound C k R H := by
  have hL := log_two_mul_nat_nonneg_1 H
  have hM : 0 ≤ Real.log (2 * ((k : ℝ) * R)) := by exact_mod_cast log_two_mul_nat_nonneg_1 (k * R)
  have hk : (k : ℝ) ≤ k ^ 3 ∧ (k : ℝ) ^ 2 ≤ k ^ 3 := by
    norm_cast
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    exact ⟨Nat.le_self_pow (by norm_num) k, Nat.pow_le_pow_right hk (by norm_num)⟩
  have b : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := mul_nonneg (by positivity) hL
  have c : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := mul_nonneg (sq_nonneg _) hM
  have a : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.2 (sq_nonneg _)) hL
  have a' : Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤
      (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    nlinarith [mul_le_mul_of_nonneg_right hk.1 (mul_nonneg (sq_nonneg (R : ℝ)) hL)]
  unfold prime_measure_bound
  rw [show (2 : ℝ) * k * R = 2 * (k * R) by ring]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hC b, mul_le_mul_of_nonneg_right hC c,
    mul_le_mul_of_nonneg_left a h₁, mul_nonneg h₂ b]

theorem eventually_log_comparison : ∀ᶠ C in atTop, d.prime_measure_condition_4 C := by
  obtain ⟨C₁, hG, hC₁⟩ := (d.eventually_prime_measure_condition.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, h_ne_zero_828, hC₂⟩ := (d.eventually_prime_finset_condition_2.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC
  intro k E R p ν hR hc hp hν
  have h_loc_4634 : E.arithmetic_compatibility_of_three_comparisons = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have hF := PrimeMatrixConstructions.integral_filtration_at_infty E hp
  rw [h_loc_4634] at hF
  have hme_111 (v) : isi_100 (E.z v).exists_maximal_ideal_of_valuation ≤ R := by simpa [hR v] using PrimeMatrixConstructions.size_le_of_bounded_filtration (E.int v)
  have h_le_1494 (v) : |(E.z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ R := by simpa [hR v] using PrimeMatrixConstructions.abs_projection_le_of_bounded (E.int v)
  have hFn : isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ≤ (k : ℝ) * R := by exact_mod_cast PrimeMatrixConstructions.size_le_of_bounded_filtration hF
  have h_monic_9 : |(E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average| ≤ (k : ℝ) * R := by exact_mod_cast PrimeMatrixConstructions.abs_projection_le_of_bounded hF
  have hL := log_two_mul_nat_nonneg_1 E.H
  have h_loc_4881 (v) : isi_100 (E.z v).exists_maximal_ideal_of_valuation * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ≤ R * (k * R) :=
    mul_le_mul (hme_111 v) hFn dist_nonneg (by positivity)
  have h_mem_2130 := Mri_100.centered_norm_sq (by exact A.mass) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))
  obtain ⟨𝔓, hd, h_loc_20222⟩ := exists_pairwise_disjoint_prime_sets E hc hp
  have h_loc_8157 (v) : Disjoint (𝔓 v) ν.supp :=
    Finset.disjoint_left.2 fun {ℓ} hℓ hs => hν ℓ hs v ((h_loc_20222 v).1 ℓ hℓ)
  have hg : ∑ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) ≤
      ∑ v, A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) +
        2 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * E.H) := by
    calc _ ≤ ∑ v, (A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) +
            k * (2 * Real.log (2 * E.H)) * (R * (k * R))) :=
          Finset.sum_le_sum fun v _ => ((h_loc_20222 v).2.2 _ _).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_loc_4881 v)
              (mul_nonneg k.cast_nonneg (mul_nonneg zero_le_two hL))))
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  obtain ⟨h_arg_5508, lie_coordinate_transform_difference⟩ := h_ne_zero_828 E p ν 𝔓 hc hp hd h_loc_8157
  have h_loc_17889 := hG.local_divisor_filtration_bound E ν
  have h_loc_1826 := log_growth_estimate_1 hC₁ hC₂ hC k R E.H
  rw [h_loc_4634] at h_arg_5508 lie_coordinate_transform_difference h_loc_17889
  push_cast at h_arg_5508 lie_coordinate_transform_difference h_loc_17889
  simp only [hR] at h_arg_5508 lie_coordinate_transform_difference
  have h_loc_21451 := PrimeMatrixConstructions.projection_weight_eq_sum_1 E hp
  have prime_bound_le (v) : 0 ≤ max (ht p - Real.log |(E.u v p : ℝ)|) 0 := le_max_right _ _
  refine ⟨?_, fun v => ?_, fun v₀ hg1 hlt => ?_⟩
  · have hmid := quadratic_prime_measure_estimate (ht p) _ h_le_1494 _ h_loc_21451 h_monic_9 (fun v => finite_prime_weight_1 (𝔓 v) (E.u v p))
      (fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (h_loc_20222 v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith
    rw [Finset.sum_add_distrib] at hmid
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmid
    linear_combination h_arg_5508 + hmid + h_loc_17889 + hg + h_loc_1826.1 + ht p * h_mem_2130
  · have h0 : 0 ≤ isi_100 (E.z v).exists_maximal_ideal_of_valuation * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation := mul_nonneg dist_nonneg dist_nonneg
    linear_combination (le_abs_self _).trans
        (DenseRationalPlaceSystem.abs_weighted_bound_le_log (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v)) +
      mul_le_mul_of_nonneg_right (log_abs_coordinate_le E hc hp v) h0 +
      mul_le_mul_of_nonneg_left (h_loc_4881 v) hL + h_loc_1826.2
  · have hu0 : E.u v₀ p = p.1 := by simp [IntegralUnimodularTuple.u, hg1]
    have hp1 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hu0 ▸ PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v₀
    have hp2 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (by rintro h0; simp [h0] at hlt : p.2 ≠ 0)
    have hq : Real.log |(p.2 : ℝ) / p.1| = ht p - Real.log |(p.1 : ℝ)| := by
      rw [PrimeMatrixConstructions.height_eq_log_den hlt, abs_div, Real.log_div (abs_ne_zero.2 hp2) (abs_ne_zero.2 hp1)]
    have hmid := quadratic_prime_measure_estimate (ht p) _ h_le_1494 _ h_loc_21451 h_monic_9
      (fun v => finite_prime_weight_1 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |(p.2 : ℝ) / p.1| else 0)
      (fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (h_loc_20222 v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        rcases eq_or_ne v v₀ with rfl | wed_100
        · simp only [hu0, ne_eq, not_true_eq_false, ↓reduceIte] at *
          linarith
        · simp only [wed_100, ne_eq, not_false_eq_true, ↓reduceIte]
          linarith
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter] at hmid
    linear_combination lie_coordinate_transform_difference v₀ hg1 hlt + hmid + h_loc_17889 + hg + h_loc_1826.1 + ht p * h_mem_2130

end SubspaceDegree
end Ari_102
