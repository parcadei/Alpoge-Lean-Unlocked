module
public import P.ExistsWeightedFiberApproximation_M11466
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.FinsetSumMemCone_M52545
public import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem log_error_bounds {N T ε : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) :
    0 ≤ N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε) ∧
      2 * (N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε)) ≤
      10 ^ 6 * N ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  have h_loc_23778 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_loc_1361 : √T ^ 2 = T := Real.sq_sqrt hT
  set Λ : ℝ := Real.log (100 * N * (T + 1) / ε ^ 2) with hΛ
  set R : ℝ := 10 * (√T + 1) ^ 2 / ε with hR
  have pol_110 : 1 ≤ T + 1 := by linarith
  have h_lt_1115 : 0 < ε ^ 2 := by positivity
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have h_loc_17465 : 1 ≤ N * (T + 1) := one_le_mul_of_one_le_of_one_le hN pol_110
  have h_loc_2944 : 100 ≤ 100 * N * (T + 1) / ε ^ 2 := by
    rw [le_div_iff₀ h_lt_1115]
    nlinarith
  have h_le_4055 : 1 ≤ Λ := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 1 ≤ 100 * N * (T + 1) / ε ^ 2 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Λ := Real.log_le_log (Real.exp_pos 1) this
  have h_le_1200 : (√T + 1) ^ 2 ≤ 2 * (T + 1) := by nlinarith [sq_nonneg (√T - 1)]
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hε]
    nlinarith
  have h_loc_14013 : R ≤ 20 * (T + 1) / ε := by
    rw [hR]
    apply div_le_div_of_nonneg_right _ hε.le
    linarith
  have h_le_4976 : (2 : ℝ) ≤ 2 * (T + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have h_le_1119 : (0 : ℝ) < N := by linarith
  have h_le_389 : R + 2 ≤ 22 * (T + 1) / ε := by
    have : 22 * (T + 1) / ε = 20 * (T + 1) / ε + 2 * (T + 1) / ε := by ring
    linarith
  have h_le_7875 : N * (R + 2) ≤ 22 * N * (T + 1) / ε := by
    calc N * (R + 2) ≤ N * (22 * (T + 1) / ε) := mul_le_mul_of_nonneg_left h_le_389 h_le_1119.le
      _ = 22 * N * (T + 1) / ε := by ring
  have h_lt_1189 : 0 < N * (R + 2) := mul_pos h_le_1119 (by linarith)
  have hS1 : (1 : ℝ) ≤ 2 * (N * (R + 2)) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hle_124 : 0 ≤ Real.log (2 * (N * (R + 2)) / ε) := Real.log_nonneg hS1
  have h_le_6259 : Real.log (2 * (N * (R + 2)) / ε) ≤ Λ := by
    apply Real.log_le_log (by linarith)
    calc 2 * (N * (R + 2)) / ε ≤ 2 * (22 * N * (T + 1) / ε) / ε := by
          apply div_le_div_of_nonneg_right _ hε.le
          linarith
      _ = 44 * N * (T + 1) / ε ^ 2 := by
          field_simp
          ring
      _ ≤ 100 * N * (T + 1) / ε ^ 2 := by
          apply div_le_div_of_nonneg_right _ h_lt_1115.le
          nlinarith
  have h_ne_zero_368 : 0 ≤ N ^ 2 * (T + 1) / ε * Λ := mul_nonneg (by positivity) (by linarith)
  have h_le_1590 : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
      44000 * (N ^ 2 * (T + 1) / ε * Λ) := by
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
          N * 2000 * (22 * N * (T + 1) / ε) * Λ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h_le_7875 (by positivity)) h_le_6259 hle_124 (by positivity)
      _ = 44000 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
  have hK0 : 0 ≤ N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) :=
    mul_nonneg (mul_nonneg (by positivity) h_lt_1189.le) hle_124
  have h_loc_17881 : √T ≤ T + 1 := by nlinarith [sq_nonneg (√T - 1)]
  have h_loc_7919 : N * (T + 1) ≤ N ^ 2 * (T + 1) / ε * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have h4 : N * (T + 1) * ε ≤ N * (T + 1) := by nlinarith
    have h_loc_5564 : 1 ≤ N * Λ := one_le_mul_of_one_le_of_one_le hN h_le_4055
    have h5 : N * (T + 1) ≤ N ^ 2 * (T + 1) * Λ := by
      calc N * (T + 1) = N * (T + 1) * 1 := by ring
        _ ≤ N * (T + 1) * (N * Λ) := mul_le_mul_of_nonneg_left h_loc_5564 (mul_nonneg (by linarith) (by linarith))
        _ = N ^ 2 * (T + 1) * Λ := by ring
    linarith
  have h3 : N * √T ≤ N * (T + 1) := mul_le_mul_of_nonneg_left h_loc_17881 h_le_1119.le
  have h_le_1265 : N * (2000 * (√T + 1 + 1)) ≤ 6000 * (N ^ 2 * (T + 1) / ε * Λ) := by nlinarith
  have h_le_5380 : 0 ≤ N * (2000 * (√T + 1 + 1)) := by positivity
  constructor
  · linarith
  · have : 10 ^ 6 * N ^ 2 * (T + 1) / ε * Λ = 10 ^ 6 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
    rw [this]
    linarith

theorem uniform_family_card_estimate (w : FlatUltrafilterModel) {ℓ : Nat.Primes} (n : w.A.X ℓ) (hn : (w.A.pl ℓ).compact_chart_density_gluing n = 0) {N : ℕ} {Γ : Type}
    [Fintype Γ] (Y : Fin N → characteristic_locus → Γ) (hY : siegel_uniformization_1 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n ProjectiveKobayashiChain.o +
      10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h_loc_3583, h_loc_10636⟩ := joint_iff_marginals_and_independence.mp hY
  have h_loc_20694 : ∀ j, Loc (Y j) := fun j => (h_loc_3583 j).1
  have h_loc_17281 : ∀ j, H (Y j) = Real.log (Fintype.card Γ) := fun j => (h_loc_3583 j).H
  have h_loc_19150 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have h_loc_23778 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_loc_1361 : √T ^ 2 = T := Real.sq_sqrt hT
  set T₀ : ℝ := √T + 1 with hT₀
  set R : ℝ := 10 * T₀ ^ 2 / ε with h_loc_18331
  set B₀ : ℝ := 2000 * (T₀ + 1) with hB₀
  have h_le_8828 : 1 ≤ T₀ := by linarith
  have hR1 : 1 ≤ R := by
    rw [h_loc_18331, le_div_iff₀ hε]
    nlinarith
  have hA : ∀ j ∈ (Finset.univ : Finset (Fin N)), w.WeightedFiberEstimate (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j)) R B₀ ε := by
    intro j _
    refine weighted_fiber_estimate_of_entropy w (h_loc_20694 j) h_le_8828 hε congruent_one_pow ?_
    rw [h_loc_17281 j]
    nlinarith
  have hp0 : ∀ j ∈ (Finset.univ : Finset (Fin N)), (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j)).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    fun j _ => (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local (h_loc_20694 j))).1
  obtain ⟨v, h_mem_2323, h_loc_15804, h_ne_zero_247⟩ := weighted_fiber_estimate_finset w (Finset.univ : Finset (Fin N)) (N := N) (by simp)
    (fun j => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j)) hp0 (fun _ => B₀) (fun _ => ε) hA hε congruent_one_pow hR1 rfl rfl
  let ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A :=
    { supp := {ℓ}
      n := Function.update (fun galois_coordinate_eq => (w.A.pl galois_coordinate_eq).exists_fixed_tripotent_of_idempotent 0) ℓ n
      compact_chart_density_gluing := by
        intro galois_coordinate_eq
        by_cases h : galois_coordinate_eq = ℓ
        · subst h
          simpa using hn
        · rw [Function.update_of_ne h]
          exact ((w.A.pl galois_coordinate_eq).filtration_projection_properties 0 0).2.1 }
  have hbs : ∀ y, polynomial_sum_bound ν y = Real.log ℓ * (w.A.pl ℓ).b y n := by
    intro y
    simp [polynomial_sum_bound, ν]
  have polynomial_criterion_of_level_bounds : local_divisor_measure ν = Real.log ℓ * dist n ProjectiveKobayashiChain.o := by
    simp [local_divisor_measure, ν]
  have h_loc_23671 : w.d.local_divisor_weight ν v = w.d.D v - Real.log ℓ * (w.A.pl ℓ).b v n := by
    simp [SubspaceDegree.local_divisor_weight, ν]
  have h1 := h_ne_zero_247 ν
  rw [h_loc_23671, polynomial_criterion_of_level_bounds] at h1
  simp only [hbs] at h1
  have hD := w.d.degree_nonneg_of_rank_zero h_mem_2323.fin
  have height_bound_scaled_monomial : prime_power_fiber_scaling_finset_sum (Finset.univ : Finset (Fin N)) (fun j => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j)) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω j => Y j ω) := by
    rw [← first_iterate_eq_joint_value w.A.toNormalizedMeasureAction h_loc_10636 h_loc_20694]
    unfold exists_iterate_close_to_constant
    simp
  have hnb : isi_100 (prime_power_fiber_scaling_finset_sum (Finset.univ : Finset (Fin N)) (fun j => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j))) ≤ √(N * T) := by
    rw [height_bound_scaled_monomial]
    have h2 := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) hY.1
    rw [h_loc_19150] at h2
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have submodule_criterion : (∑ i ∈ (Finset.univ : Finset (Fin N)), (fun _ => ε) i) + 4 * N * ε = 5 * N * ε := by
    simp
    ring
  rw [submodule_criterion] at h1 h_loc_15804
  have hdn : 0 ≤ dist n ProjectiveKobayashiChain.o := dist_nonneg
  have hbv : (w.A.pl ℓ).b v n ≤ (√(N * T) + 5 * N * ε) * dist n ProjectiveKobayashiChain.o := by
    have hv1 : isi_100 v ≤ dist v (prime_power_fiber_scaling_finset_sum (Finset.univ : Finset (Fin N)) (fun j => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j))) +
        isi_100 (prime_power_fiber_scaling_finset_sum (Finset.univ : Finset (Fin N)) (fun j => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j))) := by
      simp only [MetricCone.isi_100]
      exact dist_triangle _ _ _
    calc (w.A.pl ℓ).b v n ≤ |(w.A.pl ℓ).b v n| := le_abs_self _
      _ ≤ isi_100 v.exists_maximal_ideal_of_valuation * dist n ProjectiveKobayashiChain.o := (w.A.pl ℓ).abs_coordinate_le_mul_dist v n
      _ ≤ isi_100 v * dist n ProjectiveKobayashiChain.o := mul_le_mul_of_nonneg_right (Mri_100.size_le_of_bounded_filtration (paired_integrals_unit w.A) v) hdn
      _ ≤ (√(N * T) + 5 * N * ε) * dist n ProjectiveKobayashiChain.o := by
        apply mul_le_mul_of_nonneg_right _ hdn
        linarith
  have hθs : N * θ ≤ ∑ j : Fin N, (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have h_le_7047 : (2 : ℝ) ≤ (ℓ : ℕ) := by exact_mod_cast ℓ.2.two_le
  have hL2 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) h_le_7047
  have h_loc_5194 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h_loc_11313 : 0 < Real.log ℓ := by linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  set K : ℝ := N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) with hK
  set RootCorootAxioms : ℝ := ∑ j : Fin N, (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j)) n with h_le_6888
  have hNB : (N : ℝ) * B₀ = 2000 * (N * (T₀ + 1)) := by
    rw [hB₀]
    ring
  have hS' : ∑ j : Fin N, Real.log ℓ * (w.A.pl ℓ).b (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (Y j)) n = Real.log ℓ * RootCorootAxioms := by
    rw [h_le_6888, Finset.mul_sum]
  have h_ne_zero_1086 := mul_le_mul_of_nonneg_left hbv h_loc_11313.le
  have h_loc_10766 := mul_le_mul_of_nonneg_left hθs h_loc_11313.le
  have key : Real.log ℓ * (N * θ) ≤ (N * B₀ + K) +
      Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n ProjectiveKobayashiChain.o) := by
    calc Real.log ℓ * (N * θ) ≤ Real.log ℓ * RootCorootAxioms := h_loc_10766
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n ProjectiveKobayashiChain.o) + Real.log ℓ * (w.A.pl ℓ).b v n := by
        linarith
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n ProjectiveKobayashiChain.o) +
          Real.log ℓ * ((√(N * T) + 5 * N * ε) * dist n ProjectiveKobayashiChain.o) := by
        linarith
      _ = (N * B₀ + K) + Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n ProjectiveKobayashiChain.o) := by
        ring
  have hX : N * θ - (√(N * T) + 10 * N * ε) * dist n ProjectiveKobayashiChain.o ≤ (N * B₀ + K) / Real.log ℓ := by
    rw [le_div_iff₀ h_loc_11313]
    nlinarith
  have hc := log_error_bounds hN1 hT hε congruent_one_pow
  have h0 : 0 ≤ N * B₀ + K := by
    rw [hK, hB₀, h_loc_18331, hT₀]
    exact hc.1
  have hPi : 2 * (N * B₀ + K) ≤ 10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
    rw [hK, hB₀, h_loc_18331, hT₀]
    exact hc.2
  have height_ratio_le : (N * B₀ + K) / Real.log ℓ ≤ 2 * (N * B₀ + K) := by
    rw [div_le_iff₀ h_loc_11313]
    calc N * B₀ + K = (N * B₀ + K) * 1 := by ring
      _ ≤ (N * B₀ + K) * (2 * Real.log ℓ) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = 2 * (N * B₀ + K) * Real.log ℓ := by ring
  linarith

end com_125
