import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem real_polynomial_valuation_condition : polynomial_valuation_reduction := by
  intro cl hm hT hL hE hK L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ a a' i N ha ha' s hs c y hy hc hgm eva_108 h_loc_11950
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact eva_108 (by simpa [AnalyticLocalSection.cusp_norm_bounds] using hM.toCompatibleValuationReductions.red_zero β.1)
  have main : ∀ η > (0 : ℝ), (i - N : ℝ) * M.value_direct_sum_ge_log_card β / 2 ≤ eta_100 (b.1 c) + (i + N) * η / 2 := by
    intro η hη
    obtain ⟨m, x, y', c₀, A, h⟩ := hT L Ω F t ht hg X b S M hM hB β hβ η hη
    have hc₀ : algebraMap Ω F c₀ ≠ 0 := by simpa using h.size.1
    have hξ : m (x / algebraMap Ω F c₀) = 1 := by simpa using (h.pow_dvd_of_mem_sup_span 0).2
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hξ
    have hne_103 : X.D x ≠ 0 := by
      obtain ⟨D, hD⟩ := cl.continuous_polynomial_eq Ω F x fun e he => by
        have := (h.pow_dvd_of_mem_sup_span (e / c₀)).2
        rw [he, map_div₀, sub_self, map_zero] at this
        exact absurd (this ▸ le_max_left _ _) (by simp)
      intro h0
      rw [cl.field_algebra_condition_10 Ω F X.D D X.x X.hD] at hD
      simp [h0] at hD
    set u := x / X.D x with hu
    have hu0 : u ≠ 0 := div_ne_zero hx0 hne_103
    have mab_100 := hE Ω F b.1 m (x / algebraMap Ω F c₀) c₀ A (fun e => (h.pow_dvd_of_mem_sup_span e).1) hξ h.size.2.1.le h.le
      (fun f hf => by
        obtain ⟨e, he, f', hf', f'', hf'', rfl⟩ := h.split f hf
        refine ⟨e, he, f', hf', f'', hf'', ?_⟩
        have e' : y' = algebraMap Ω F c₀ ^ 2 / x := by rw [eq_div_iff hx0, mul_comm, h.mul, map_pow]
        rw [e', Algebra.smul_def, Algebra.smul_def]
        field_simp) i
    obtain ⟨wed_100, hlead⟩ := hL Ω F X.D u (u ^ a) (u ^ a') i s hs.2
    have small := hK Ω F b.1 m (x / algebraMap Ω F c₀) (b.1 c₀) (u • X.D) i h.size.2.1.le
      (by
        rw [Derivation.smul_apply, div_eq_inv_mul x (algebraMap Ω F c₀), ← map_inv₀, ← Algebra.smul_def,
          Derivation.map_smul, smul_comm, smul_eq_mul, hu, div_mul_cancel₀ _ hne_103])
      (fun f => by
        have := h.aev_100 f
        rwa [Derivation.smul_apply, smul_eq_mul, hu, div_mul_eq_mul_div])
      (hm.gaussSum L Ω F t ht X b m _ h.pow_dvd_of_mem_sup_span) _
      (tmul_mul_mem_sums (fun f hf => mab_100 (mul_comm f _ ▸ (h.form a ha f hf.1 hf.2).1))
        (fun f hf => mab_100 (mul_comm f _ ▸ (h.form a' ha' f hf.1 hf.2).1)) hs.1) wed_100
    have e : u ^ a * u ^ a' * u ^ i * exists_congruent_lift_of_small_coordinates X.D i s = algebraMap Ω F c * (y * u ^ (a + a' + i)) := by
      rw [hgm, Algebra.smul_def, zpow_add₀ hu0, zpow_add₀ hu0, zpow_natCast]
      ring
    have h1 : b.1 c ≠ 0 := by simpa using hc
    have h2 : m (y * u ^ (a + a' + i)) ≠ 0 := by simpa using ⟨hy0, zpow_ne_zero _ (by simpa using hu0)⟩
    rw [hlead, e, map_mul, (h.pow_dvd_of_mem_sup_span c).1] at small
    have h3 := ratio_multiplier_antitone (mul_ne_zero h1 h2) small
    rw [val_131 h1 h2, matrix_bounds_of_pow] at h3
    have h4 := (h.form (a + a' + i) (by omega) y hy.1 hy.2).2 eva_108
    have h5 : 0 ≤ eta_100 (b.1 c₀) := subspace_measure_nonneg_1 h.size.2.1.le
    have abv_100 := h.size.2.2.1
    have h7 := h.size.2.2.2
    have h_loc_9582 : (β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) : ℝ) ≤ N := by exact_mod_cast h_loc_11950
    have h_loc_102 := mul_le_mul_of_nonneg_right h_loc_9582 (by linarith : 0 ≤ (M.value_direct_sum_ge_log_card β + η) / 2)
    have hlo_156 := mul_le_mul_of_nonneg_left abv_100 (by positivity : (0 : ℝ) ≤ i)
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : (0 : ℝ) < i + N + 1 := by positivity
  refine (main (ε / (i + N + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ two_pos, mul_div_assoc', div_le_iff₀ hp]
  have : (0 : ℝ) ≤ i + N := by positivity
  nlinarith

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
