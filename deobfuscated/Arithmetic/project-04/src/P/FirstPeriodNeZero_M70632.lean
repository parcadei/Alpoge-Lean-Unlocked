module
public import P.AnalyticTruncationOrder_M64584

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily

open Real

namespace derivative_exponential_decay

private lemma first_period_ne_zero_2 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private lemma analytic_truncation_order_odd (l : ℝ) (T : ℕ) : Odd (analytic_truncation_order l T) := by
  unfold analytic_truncation_order
  exact odd_two_mul_add_one _

private lemma scaled_error_le_exp_mul_period (Λ : PeriodPair) (p T a : ℕ) (l : ℝ) (hp : 0 < p) (ha : a ≤ T)
    (hω : ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100)) :
    (p : ℝ) * (a + 1) * analytic_error_bound p T l ≤ Real.exp (-l ^ 2) * ‖Λ.ω₁‖ := by
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero_2 Λ)
  have h_loc_18163 : (0 : ℝ) < p := by exact_mod_cast hp
  have hE : 0 < Real.exp (l / 100) := Real.exp_pos _
  have hr : 0 < Real.exp (-l ^ 2) := Real.exp_pos _
  have h_loc_10277 : (a : ℝ) + 1 ≤ T + 1 := by gcongr
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hinv : 1 ≤ ‖Λ.ω₁‖ * Real.exp (l / 100) := by
    rw [inv_le_iff_one_le_mul₀ hw] at hω
    rwa [mul_comm] at hω
  unfold analytic_error_bound
  rw [show (p : ℝ) * (a + 1) * (Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))) =
      Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) / Real.exp (l / 100) by
    field_simp]
  rw [div_le_iff₀ hE]
  have hq : ((a : ℝ) + 1) / (T + 1) ≤ 1 := by rw [div_le_one hT]; exact h_loc_10277
  calc Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) ≤ Real.exp (-l ^ 2) * 1 := by gcongr
    _ ≤ Real.exp (-l ^ 2) * (‖Λ.ω₁‖ * Real.exp (l / 100)) := by gcongr
    _ = Real.exp (-l ^ 2) * ‖Λ.ω₁‖ * Real.exp (l / 100) := by ring

end derivative_exponential_decay

open derivative_exponential_decay in
theorem derivative_decay_estimate : derivative_exponential_decay := by
  intro h_loc_6480 h_arg_10321 h_loc_25078 h_arg_8552 h_loc_20711 p _ Λ N T l S S' G G' c hp3 hodd hl h_loc_10644 hω mat_106 hT h_mem_894 hN hG hG' hc hcb h_loc_15324 a ha k hk
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero_2 Λ)
  obtain ⟨hrn, h_loc_14562, h_loc_15574⟩ := h_loc_20711 p N T l ‖Λ.ω₁‖ hp3 hl hw hω mat_106 hT h_mem_894 hN
  have level_ne_one : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hY : (1 : ℝ) ≤ l ^ 7 := one_le_pow₀ level_ne_one
  have pol_110 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ level_ne_one) hT
    exact_mod_cast this
  have h_le_5085 : 1 / (8 * l) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have h_loc_20398 : Real.exp (-l ^ 2) ≤ 1 / 4 := h_loc_14562.trans h_le_5085
  have rea_104 : Real.exp (-l ^ 2) ≤ 1 / 2 := h_loc_20398.trans (by norm_num)
  have hn₁ : 1 ≤ analytic_truncation_order l T := by unfold analytic_truncation_order; omega
  have hbounds := h_arg_10321 p Λ l (l ^ 7) (N * 2 ^ T * Real.exp l) S S' G G' c (by positivity) hG hG' hc hcb
  obtain ⟨hA1, hA2, h_loc_24806⟩ := hbounds
  have ring_hom_ext_of_surjective_mod := h_loc_6480 (modular_matrix_sum G G' c) (l ^ 7) (analytic_growth_factor p N T l ‖Λ.ω₁‖)
    (Real.exp (-(3 * l ^ 2 * T))) (Real.exp (-l ^ 2)) (analytic_truncation_order l T) (2 * T)
    (analytic_truncation_order_odd l T) hY (by omega) (Real.exp_pos _) rea_104 hA1 hA2
    (fun t s ht hs => ⟨(h_loc_24806 t s ht hs).1, by
      refine (h_loc_24806 t s ht hs).2.trans ?_
      unfold analytic_growth_factor; linarith⟩)
    (fun i hi j hj => by simpa using h_loc_15324 i hi j hj)
  have hσ : (0 : ℝ) < (8 * l) ^ (-(12 * l * l ^ 7)) := Real.rpow_pos_of_pos (by linarith) _
  have hR : 0 < analytic_error_bound p T l := by unfold analytic_error_bound; positivity
  have h_loc_14253 := h_arg_8552 p Λ c S S' (modular_matrix_sum G G' c) a k (analytic_truncation_order l T) (Real.exp (-l ^ 2))
    (analytic_error_bound p T l) (analytic_error_bound_2 p N T l ‖Λ.ω₁‖) ((8 * l) ^ (-(12 * l * l ^ 7)))
    hodd h_loc_10644 hn₁ hR hσ hrn h_loc_20398 (scaled_error_le_exp_mul_period Λ p T a l (by omega) ha hω)
    (fun t ht => ⟨hG.2.1 t (ht.trans h_loc_14562), hG'.2.1 t (ht.trans h_loc_14562)⟩)
    (fun t s ht hs => by simpa [analytic_error_bound_2] using ring_hom_ext_of_surjective_mod t s ht hs)
    (fun t s ht polynomial_criterion_of_level_bounds => h_loc_25078 p Λ l (l ^ 7) S S' G G' c t s hodd h_loc_10644 (by positivity) hG hG' ht polynomial_criterion_of_level_bounds)
  exact h_loc_14253.trans_lt (h_loc_15574 k hk)

end Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily
