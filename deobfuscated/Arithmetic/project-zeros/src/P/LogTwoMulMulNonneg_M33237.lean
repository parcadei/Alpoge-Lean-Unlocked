module

public import P.LogCoveringBound_M95052

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem nat_cast_le_cube (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k)
    nlinarith

theorem log_two_mul_mul_nonneg (a b : ℕ) : 0 ≤ Real.log (2 * ((a : ℝ) * b)) := by
  have h : (2 * ((a : ℝ) * b)) = ((2 * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem log_twice_nat_product_nonneg (H a b : ℕ) : 0 ≤ Real.log (2 * (H : ℝ) * ((a : ℝ) * b)) := by
  have h : (2 * (H : ℝ) * ((a : ℝ) * b)) = ((2 * H * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem log_bound_of_prime_sum_with_error {C : ℝ} (hC : 920 ≤ C) : d.prime_measure_condition_4 C := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, h_prime_20⟩ := exists_prime_divisible_values_log_bound E hc hp
  have hdisj : ∀ v, Disjoint (𝔓 v) ν.supp := fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((h_prime_20 v).1 ℓ h1)
  have hL : 0 ≤ Real.log (2 * (E.H : ℝ)) := log_two_mul_nat_nonneg E.H
  have h_loc_17200 : E.arithmetic_compatibility_of_three_comparisons = k * R := total_weight_eq_mul_of_constant E hR
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by exact_mod_cast h_loc_17200
  have hpe := prime_measure_hypothesis_of_two_hundred_le d (le_refl 200) E p ν 𝔓 hc hp hd hdisj
  have hg := filtered_product_weight_bound d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hfc : isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ≤ E.arithmetic_compatibility_of_three_comparisons := PrimeMatrixConstructions.size_le_of_bounded_filtration (PrimeMatrixConstructions.integral_filtration_at_infty E hp)
  have bounded_integral_weighted_coeff : ∀ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation ≤ R := fun v => by
    have := PrimeMatrixConstructions.size_le_of_bounded_filtration (E.int v); rwa [hR v] at this
  have hnn : ∀ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation ≤ R * (k * R) := fun v => by
    rw [← h_loc_4634]; exact mul_le_mul (bounded_integral_weighted_coeff v) hfc dist_nonneg (Nat.cast_nonneg _)
  have h_loc_4271 : ∑ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) ≤
      ∑ v, A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    have : ∀ v, ∑ ℓ ∈ 𝔓 v, A.prime_shift_pairing ℓ (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) ≤
        A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) + k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R)) := by
      intro v
      have h1 := (h_prime_20 v).2.2 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v)
      have h3 : 0 ≤ (k : ℝ) * (2 * Real.log (2 * (E.H : ℝ))) := by positivity
      have := mul_le_mul_of_nonneg_left (hnn v) h3
      linarith
    calc _ ≤ ∑ v, (A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => this v
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := log_covering_bound hC k R E.H (fun h => by rw [← h_loc_17200] at h; exact PrimeMatrixMethods.one_le_height_3 E h)
  have pol_110 := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_two_mul_mul_nonneg k R)
  have polynomial_relation_iff := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (log_twice_nat_product_nonneg E.H k R)
  rw [h_loc_4634] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := quadratic_prime_measure_estimate E hp hR (ht p) (ln := fun v => finite_prime_weight_1 (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by
        have h1 := (h_prime_20 v).2.1
        have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith)
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_loc_4634] at mid
    linarith [hpe.1]
  · have hu := PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v
    have h1 := DenseRationalPlaceSystem.abs_weighted_bound_le_log hu (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v)
    have h2 := log_abs_coordinate_le E hc hp v
    have form_nonneg_of_mem : 0 ≤ isi_100 (E.z v).exists_maximal_ideal_of_valuation * isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 form_nonneg_of_mem
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have abv_100 : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (nat_cast_le_cube k) (by positivity)
    have h7 := le_abs_self (A.local_exponent_sum_sub_correction (E.u v p) (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v))
    have combined_bound_eq : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * (E.H : ℝ)) := by positivity
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp [IntegralUnimodularTuple.u, hv₀]
    have hp1 : p.1 ≠ 0 := hu0 ▸ PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v₀
    have hp2 : p.2 ≠ 0 := by
      intro h; rw [h] at hlt; simp at hlt
    have h_loc_19600 : ht p = Real.log |(p.2 : ℝ)| := PrimeMatrixConstructions.height_eq_log_den hlt
    have h_le_2899 : Real.log |((p.2 / p.1 : ℚ) : ℝ)| = Real.log |(p.2 : ℝ)| - Real.log |(p.1 : ℝ)| := by
      push_cast
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by exact_mod_cast hp2)) (abs_ne_zero.mpr (by exact_mod_cast hp1))]
    have mid := quadratic_prime_measure_estimate E hp hR (ht  p)
      (ln := fun v => finite_prime_weight_1 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (δ := fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (by split_ifs <;> simp) (by positivity))
      (fun v => by
        have h1 := (h_prime_20 v).2.1
        by_cases wed_100 : v = v₀
        · subst wed_100
          simp only [ne_eq, eq_self_iff_true, not_true_eq_false, ite_true, ite_false]
          have h_loc_21736 : Real.log |(E.u v p : ℝ)| = Real.log |(p.1 : ℝ)| := by rw [hu0]
          linarith
        · have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
          simp only [ne_eq, wed_100, not_false_eq_true, if_true, if_false]
          linarith)
    beta_reduce at mid
    have hsum : ∑ v, ((E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) *
        (finite_prime_weight_1 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0) =
        ∑ v, ((E.R v : ℝ) - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * finite_prime_weight_1 (𝔓 v) (E.u v p) +
          ((E.R v₀ : ℝ) - (E.z v₀).mul_volume_ball_le_lintegral_of_circle_average) * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      h_loc_4634] at mid
    have h_loc_18855 := hpe.2 v₀ hv₀ hlt
    have hb : d.leading_derivative_estimate (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v₀) E.arithmetic_compatibility_of_three_comparisons (E.R v₀) (p.2 / p.1) =
        d.leading_derivative_estimate (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) (E.z v₀) (k * R) R (p.2 / p.1) := by rw [h_loc_17200, hR v₀]
    rw [hb] at h_loc_18855
    rw [Finset.sum_filter]
    linarith

end com_125.EquivariantRadialContraction
