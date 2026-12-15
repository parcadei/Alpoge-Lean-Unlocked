import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446
import P.SummableWeightedZeroOrders_M63569
import P.AnalyticOrderNeTop_M08201

namespace Deduction_1
namespace Core
namespace DirichletSeries

open Complex Filter Topology Metric

private lemma exists_uniform_zero_distance_bound (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s : ℂ)
    (hs : F s ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ ρ : ℂ, F ρ = 0 → 1 + ‖ρ‖ ≤ M * ‖s - ρ‖ := by
  have hopen : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF.continuous continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen s hs
  refine ⟨(1 + ‖s‖) / ε + 1, by positivity, fun ρ hρ => ?_⟩
  have hd : ε ≤ ‖s - ρ‖ := by
    by_contra h
    push Not at h
    have hmem : ρ ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h
    exact hball hmem hρ
  have h_loc_16003 : ‖ρ‖ ≤ ‖s‖ + ‖s - ρ‖ := by
    have h := norm_sub_norm_le ρ s
    rw [norm_sub_rev] at h
    linarith
  have h1 : 1 + ‖s‖ ≤ (1 + ‖s‖) / ε * ‖s - ρ‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [add_mul, one_mul]
  linarith

private lemma reciprocal_difference_decay_at_zeros (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s s₁ : ℂ) (hs : F s ≠ 0)
    (hs₁ : F s₁ ≠ 0) :
    ∃ K : ℝ, ∀ ρ : ℂ, F ρ = 0 →
      ‖1 / (s - ρ) - 1 / (s₁ - ρ)‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  obtain ⟨M, hM, hMb⟩ := exists_uniform_zero_distance_bound F hF s hs
  obtain ⟨M₁, hM₁, h_arg_261⟩ := exists_uniform_zero_distance_bound F hF s₁ hs₁
  refine ⟨‖s₁ - s‖ * M * M₁, fun ρ hρ => ?_⟩
  have eva_108 : s - ρ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; exact hs (h ▸ hρ)
  have h_loc_15711 : s₁ - ρ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; exact hs₁ (h ▸ hρ)
  have heq : 1 / (s - ρ) - 1 / (s₁ - ρ) = (s₁ - s) / ((s - ρ) * (s₁ - ρ)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  have hx1 : (1 : ℝ) ≤ 1 + ‖ρ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hxpos : (0 : ℝ) < 1 + ‖ρ‖ := by linarith
  have hA : 0 < ‖s - ρ‖ := norm_pos_iff.mpr eva_108
  have hB : 0 < ‖s₁ - ρ‖ := norm_pos_iff.mpr h_loc_15711
  have h_loc_10152 : ((1 + ‖ρ‖) ^ 2)⁻¹ ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
    rw [Real.rpow_neg hxpos.le]
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (7 / 4 : ℝ) ≤ 2 by norm_num)
    rw [Real.rpow_two] at h
    exact inv_anti₀ (by positivity) h
  have hx2 : (1 + ‖ρ‖) ^ 2 ≤ M * M₁ * (‖s - ρ‖ * ‖s₁ - ρ‖) := by
    have h := mul_le_mul (hMb ρ hρ) (h_arg_261 ρ hρ) hxpos.le (by positivity)
    nlinarith [h]
  calc ‖s₁ - s‖ / (‖s - ρ‖ * ‖s₁ - ρ‖) ≤ ‖s₁ - s‖ * M * M₁ * ((1 + ‖ρ‖) ^ 2)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have h : 1 ≤ M * M₁ * (‖s - ρ‖ * ‖s₁ - ρ‖) * ((1 + ‖ρ‖) ^ 2)⁻¹ := by
          rw [le_mul_inv_iff₀ (by positivity)]
          linarith
        calc ‖s₁ - s‖ = ‖s₁ - s‖ * 1 := (mul_one _).symm
          _ ≤ ‖s₁ - s‖ * (M * M₁ * (‖s - ρ‖ * ‖s₁ - ρ‖) * ((1 + ‖ρ‖) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h (norm_nonneg _)
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h_loc_10152 (by positivity)

theorem re_log_deriv_eq_weighted_sum (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    ∃ κ : ℝ, ∀ s : ℂ, F s ≠ 0 →
      (logDeriv F s).re = κ + weighted_functional F (fun ρ => (s.re - 1 / 2) / ‖s - ρ‖ ^ 2) := by
  have h2 : F 2 ≠ 0 := by
    intro h
    have h' := hz 2 h
    norm_num at h'
  have h_loc_18314 : {t : ℝ | F (1 / 2 + t * I) = 0}.Countable := by
    have hc := is_admissible_height_set.countable_zero_set F hF 2 h2
    have hpre : {t : ℝ | F (1 / 2 + t * I) = 0} =
        (fun t : ℝ => (1 / 2 : ℂ) + t * I) ⁻¹' {ρ : ℂ | F ρ = 0} := rfl
    rw [hpre]
    refine hc.preimage ?_
    intro a b hab
    have h := congrArg Complex.im hab
    simpa using h
  obtain ⟨t₀, ht₀⟩ : ∃ t : ℝ, F (1 / 2 + t * I) ≠ 0 := by
    by_contra eva_108
    push Not at eva_108
    exact Cardinal.not_countable_real (h_loc_18314.mono fun t _ => eva_108 t)
  set s₁ : ℂ := 1 / 2 + t₀ * I with h_arg_1024
  have h_loc_3487 : s₁.re = 1 / 2 := by simp [s₁]
  refine ⟨(logDeriv F s₁).re, fun s hs => ?_⟩
  have hsub := log_derivative_sub_eq_sum F hF hG s s₁ hs ht₀
  obtain ⟨K, hK⟩ := reciprocal_difference_decay_at_zeros F hF s s₁ hs ht₀
  have hsum : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (s - ρ) - 1 / (s₁ - ρ))) :=
    summable_zero_orders_of_bound F hF hG 2 h2 (fun ρ => 1 / (s - ρ) - 1 / (s₁ - ρ)) K hK
  have exh_100 : logDeriv F s = logDeriv F s₁ + exists_uniform_lattice_sum_bound_1 F (fun ρ => 1 / (s - ρ) - 1 / (s₁ - ρ)) := by
    rw [← hsub]; ring
  rw [exh_100, Complex.add_re]
  congr 1
  unfold exists_uniform_lattice_sum_bound_1 weighted_functional
  rw [Complex.re_tsum hsum]
  refine tsum_congr fun ρ => ?_
  have hρ : (ρ : ℂ).re = 1 / 2 := hz _ ρ.2
  rw [show ((analyticOrderNatAt F (ρ : ℂ) : ℕ) : ℂ) =
      (((analyticOrderNatAt F (ρ : ℂ) : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.sub_re, one_div, one_div, Complex.inv_re, Complex.inv_re, Complex.sub_re,
    Complex.sub_re, h_loc_3487, hρ, Complex.normSq_eq_norm_sq]
  simp

end DirichletSeries
end Core
end Deduction_1
