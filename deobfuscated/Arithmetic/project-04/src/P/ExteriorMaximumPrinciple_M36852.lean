import P.ExistsBihomogeneousCoordinates_M86068

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace AnalyticMeasure_1

theorem exterior_maximum_principle {v : ℂ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hc : ContinuousOn v {s | 1 ≤ ‖s‖})
    (hlim : Tendsto v (Bornology.cobounded ℂ) (𝓝 0))
    (exists_chain_preimage : ∀ s, 1 < ‖s‖ → 0 < v s → IsLocalMax v s → ∀ᶠ z in 𝓝 s, v z = v s)
    (h_loc_16330 : ∀ s, ‖s‖ = 1 → v s ≤ b) {s : ℂ} (hs : 1 ≤ ‖s‖) : v s ≤ b := by
  by_contra hlt
  have hbs : b < v s := not_le.mp hlt
  have hpos : 0 < v s := hb.trans_lt hbs
  have nonvanishing_on_closed_ball_of_frequently : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hK : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ v ⁻¹' Ici (v s)) := by
    refine Metric.isCompact_of_isClosed_isBounded (hc.preimage_isClosed_of_isClosed nonvanishing_on_closed_ball_of_frequently isClosed_Ici) ?_
    refine Bornology.IsBounded.subset ?_ inter_subset_right
    rw [Bornology.isBounded_def]
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with z hz
    exact not_le.mpr hz
  obtain ⟨y, hy, h_arg_4383⟩ := hK.exists_isMaxOn ⟨s, hs, le_refl (v s)⟩ (hc.mono inter_subset_left)
  have szp_100 : ∀ z : ℂ, 1 ≤ ‖z‖ → v z ≤ v y := fun z hz => by
    by_cases h : v s ≤ v z
    · exact h_arg_4383 ⟨hz, h⟩
    · exact (not_le.mp h).le.trans hy.2
  have hK' : IsCompact ({z : ℂ | 1 ≤ ‖z‖} ∩ v ⁻¹' Ici (v y)) :=
    hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed nonvanishing_on_closed_ball_of_frequently isClosed_Ici)
      fun z hz => ⟨hz.1, le_trans (b := v y) hy.2 hz.2⟩
  obtain ⟨w, hw, h_loc_8656⟩ := hK'.exists_isMaxOn ⟨y, hy.1, le_refl (v y)⟩ continuous_norm.continuousOn
  have hlo_119 : v s ≤ v w := le_trans hy.2 hw.2
  have hw1 : 1 < ‖w‖ := lt_of_le_of_ne hw.1 fun h => absurd (h_loc_16330 w h.symm) (not_le.mpr (hbs.trans_le hlo_119))
  have h_loc_19040 : ∀ᶠ z in 𝓝 w, 1 < ‖z‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hw1
  have hloc : IsLocalMax v w := h_loc_19040.mono fun z hz => (szp_100 z hz.le).trans hw.2
  have hnorm : IsLocalMax (fun z : ℂ => ‖z‖) w := by
    filter_upwards [h_loc_19040, exists_chain_preimage w hw1 (hpos.trans_le hlo_119) hloc] with z hz hz'
    exact h_loc_8656 ⟨hz.le, show v y ≤ v z from hz' ▸ hw.2⟩
  have h_mem_1760 : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[>] 1) (𝓝 w) := by
    have : Continuous fun t : ℝ => (t : ℂ) * w := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, mem_base_of_mem_dvr_localizations⟩ := ((h_mem_1760.eventually hnorm).and self_mem_nhdsWithin).exists
  beta_reduce at ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at ht
  nlinarith

theorem le_of_forall_pow_le_mul_pow {u b K : ℝ} (hb : 0 ≤ b) (h : ∀ k : ℕ, u ^ k ≤ K * b ^ k) : u ≤ b := by
  by_contra hlt
  have hbu : b < u := not_le.mp hlt
  rcases hb.eq_or_lt with rfl | hb'
  · have := h 1
    simp at this
    linarith
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K ((one_lt_div hb').mpr hbu)
    rw [div_pow, lt_div_iff₀ (pow_pos hb' k)] at hk
    exact absurd (h k) (not_le.mpr hk)

end AnalyticMeasure_1

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
