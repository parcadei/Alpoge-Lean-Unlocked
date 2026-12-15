module
public import P.ExistsBoundedCounterexampleCondition_M60024

@[expose] public section

open Filter Topology

namespace Ari_102.number_field_zeta_condition.ZetaLogBounds
open UltrafilterScale
variable {R : UltrafilterScale}

theorem proportional_ratio_tendsto_constant {f : ℕ → ℝ} {t : ℝ} (h : ∀ i, f i = t * R.J i) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [index_tendsto_at_top.eventually_gt_atTop 0] with i blo_104
  rw [h, mul_div_cancel_right₀ _ blo_104.ne']

theorem tendsto_div_of_bounded_difference {f g : ℕ → ℝ} {t C : ℝ} (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (h : ∀ᶠ i in (R.U : Filter ℕ), |f i - g i| ≤ C) : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  have h0 : Tendsto (fun i => (f i - g i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop index_tendsto_at_top)
    filter_upwards [h, index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
    rw [Real.norm_eq_abs, abs_div, abs_of_pos blo_104]
    exact div_le_div_of_nonneg_right hi blo_104.le
  have hs := hg.add h0
  rw [add_zero] at hs
  exact hs.congr fun i => by ring

theorem eventually_two_le_of_log_limit {u : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 t)) : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds ht)] with i hi
  by_contra hlt
  rcases (show u i = 0 ∨ u i = 1 by omega) with h0 | h0 <;> simp [h0] at hi

theorem finite_family_count_mono {u v : ℕ → ℕ} (wed_100 : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations v)) (h : ∀ i, u i ≤ v i) : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations u) := by
  obtain ⟨C, hC⟩ := wed_100
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa [algebraic_relation_of_cofinite_specializations] using (Nat.cast_le (α := ℝ)).2 (h i)

end Ari_102.number_field_zeta_condition.ZetaLogBounds
