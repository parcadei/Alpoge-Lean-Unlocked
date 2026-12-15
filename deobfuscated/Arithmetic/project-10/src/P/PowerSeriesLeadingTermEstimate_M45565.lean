module
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

open Real UpperHalfPlane

private lemma has_fpower_series_of_eventually_has_sum (c : ℕ → ℂ) (φ : ℂ → ℂ)
    (h : ∀ᶠ q in nhds (0 : ℂ), HasSum (fun j : ℕ => c j * q ^ j) (φ q)) :
    HasFPowerSeriesAt φ (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h
  set p := FormalMultilinearSeries.ofScalars ℂ c
  have hq : dist ((ρ / 2 : ℝ) : ℂ) 0 < ρ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hsum := hball hq
  have h_loc_1568 : ((ρ / 2).toNNReal : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    have ht := hsum.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    refine ht.congr fun n => ?_
    rw [Real.coe_toNNReal _ (by positivity), FormalMultilinearSeries.ofScalars_norm, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpos : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 (by positivity))) h_loc_1568
  refine (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt.congr ?_
  filter_upwards [h] with q hq
  rw [← hq.tsum_eq]
  simp [FormalMultilinearSeries.sum, p, mul_comm]

private lemma coeff_mul_of_lower_vanishing (B A : PowerSeries ℂ) (hB : PowerSeries.constantCoeff B = 1)
    (e : ℕ) (hA : ∀ j < e, PowerSeries.coeff j A = 0) (n : ℕ) (hn : n ≤ e) :
    PowerSeries.coeff n (B * A) = PowerSeries.coeff n A := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
  · simp [hB]
  · intro x hx hx0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : x.1 ≠ 0 := fun h => hx0 (Prod.ext h (by simp only at hx ⊢; omega))
    rw [hA x.2 (by omega), mul_zero]
  · intro h
    exact absurd (by simp) h
theorem power_series_leading_term_estimate (r : ℝ) (hr : 0 < r) (φ : ℂ → ℂ) (B : PowerSeries ℂ)
    (a : PowerSeries ℤ) (e₀ : ℕ) (hφ : AnalyticOnNhd ℂ φ (Metric.closedBall 0 r))
    (hB : PowerSeries.constantCoeff B = 1) (ha : a ≠ 0) (he₀ : ∀ j < e₀, PowerSeries.coeff j a = 0)
    (hP : ∀ᶠ q in nhds (0 : ℂ), HasSum
      (fun j : ℕ => PowerSeries.coeff j (B * a.map (Int.castRingHom ℂ)) * q ^ j) (φ q)) :
    ∃ (e : ℕ) (G : ℂ → ℂ), e₀ ≤ e ∧ AnalyticOnNhd ℂ G (Metric.closedBall 0 r) ∧ 1 ≤ ‖G 0‖ ∧
      ∀ q : ℂ, φ q = q ^ e * G q := by
  classical
  set A := a.map (Int.castRingHom ℂ) with h_arg_14139
  have hex : ∃ j, PowerSeries.coeff j a ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (PowerSeries.ext fun j => by simpa using h j)
  set e := Nat.find hex
  have hlt : ∀ j < e, PowerSeries.coeff j a = 0 := fun j hj => not_not.1 (Nat.find_min hex hj)
  have eva_108 : PowerSeries.coeff e a ≠ 0 := Nat.find_spec hex
  have he : e₀ ≤ e := by
    by_contra h
    exact eva_108 (he₀ e (not_le.1 h))
  have h_loc_24499 : ∀ j, PowerSeries.coeff j A = ((PowerSeries.coeff j a : ℤ) : ℂ) := fun j => by
    simp [h_arg_14139, PowerSeries.coeff_map]
  have h_lt_1164 : ∀ j < e, PowerSeries.coeff j A = 0 := fun j hj => by simp [h_loc_24499, hlt j hj]
  set c : ℕ → ℂ := fun j => PowerSeries.coeff j (B * A) with h_arg_12545
  have hp := has_fpower_series_of_eventually_has_sum c φ hP
  set G : ℕ → ℂ → ℂ := fun k => (Function.swap dslope 0)^[k] φ with h_loc_7129
  have hne_106 : ∀ k, G k 0 = c k := by
    intro k
    show (Function.swap dslope 0)^[k] φ 0 = c k
    rw [← (hp.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1,
      ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
      FormalMultilinearSeries.coeff_ofScalars]
  refine ⟨e, G e, he, ?_, ?_, ?_⟩
  · set U := {z | AnalyticAt ℂ φ z}
    have hU : IsOpen U := isOpen_analyticAt ℂ φ
    have hsub : Metric.closedBall 0 r ⊆ U := fun z hz => hφ z hz
    have h_loc_10578 : U ∈ nhds (0 : ℂ) := hU.mem_nhds (hsub (Metric.mem_closedBall_self hr.le))
    have hd : ∀ k, DifferentiableOn ℂ (G k) U := by
      intro k
      induction k with
      | zero =>
        exact fun z hz => (show AnalyticAt ℂ φ z from hz).differentiableAt.differentiableWithinAt
      | succ k ih =>
        have hk : G (k + 1) = dslope (G k) 0 := Function.iterate_succ_apply' _ _ _
        rw [hk]
        exact (Complex.differentiableOn_dslope h_loc_10578).2 ih
    exact ((hd e).analyticOnNhd hU).mono hsub
  · rw [hne_106, h_arg_12545]
    simp only
    rw [coeff_mul_of_lower_vanishing B A hB e h_lt_1164 e le_rfl, h_loc_24499, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs eva_108
  · intro q
    have hz : ∀ k < e, (Function.swap dslope (0 : ℂ))^[k] φ 0 = 0 := fun k hk => by
      have := hne_106 k
      rw [h_loc_7129] at this
      simp only at this
      rw [this, h_arg_12545]
      simp only
      rw [coeff_mul_of_lower_vanishing B A hB e h_lt_1164 k hk.le, h_lt_1164 k hk]
    have := pow_sub_smul_iterate_dslope_of_zero e hz q
    simpa [h_loc_7129, smul_eq_mul] using this.symm

end Corollaries_1
