module

public import P.WeightedNormMulLe_M04716
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ExtendedRiemannHypothesis_1.AnalyticMeasure_2

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem analytic_order_poisson_bound (D : FiniteComplexExpansion sh) (k : D.idx) (t0 : ℝ) : ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ,
    ∀ δ s : ℝ, 0 < δ → δ ≤ r → |s| ≤ r →
      |D.weighted_norm_mul_le k δ (t0 + s) -
          (analyticOrderNatAt (D.fn k) (1 / 2 + t0 * I) : ℝ) * (δ / (δ ^ 2 + s ^ 2))| ≤ M := by
  set ρ : ℂ := 1 / 2 + t0 * I with hρ
  have period_pairing_add_left_1 : AnalyticOnNhd ℂ (D.fn k) Set.univ := fun z _ => (D.exists_polynomial_of_growth k).analyticAt z
  have h2 : analyticOrderAt (D.fn k) 2 ≠ ⊤ := by
    have h_loc_9568 : D.fn k 2 ≠ 0 := D.differential_condition_on k 2 (by norm_num)
    rw [((D.exists_polynomial_of_growth k).analyticAt 2).analyticOrderAt_eq_zero.mpr h_loc_9568]
    exact ENat.zero_ne_top
  have h_loc_15463 : analyticOrderAt (D.fn k) ρ ≠ ⊤ :=
    period_pairing_add_left_1.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ _)
      (Set.mem_univ _) h2
  set m := analyticOrderNatAt (D.fn k) ρ with hm
  have h_loc_21093 : analyticOrderAt (D.fn k) ρ = m := (Nat.cast_analyticOrderNatAt h_loc_15463).symm
  obtain ⟨g, hga, hgne, hfg⟩ := ((D.exists_polynomial_of_growth k).analyticAt ρ).analyticOrderAt_eq_natCast.mp h_loc_21093
  have exi_115 : ∀ᶠ z in nhds ρ, D.fn k z = (z - ρ) ^ m • g z ∧ AnalyticAt ℂ g z ∧ g z ≠ 0 :=
    hfg.and (hga.eventually_analyticAt.and (hga.continuousAt.eventually_ne hgne))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp exi_115
  have hKsub : Metric.closedBall ρ (ε / 2) ⊆ Metric.ball ρ ε :=
    Metric.closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn (logDeriv g) (Metric.closedBall ρ (ε / 2)) := by
    intro z hz
    have hz' := hball z (hKsub hz)
    exact ((hz'.2.1.deriv.continuousAt).div hz'.2.1.continuousAt hz'.2.2).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall ρ (ε / 2)).exists_bound_of_continuousOn hcont
  refine ⟨ε / 4, by positivity, M, fun δ s hδ hδr hs => ?_⟩
  set z : ℂ := 1 / 2 + δ + ((t0 + s : ℝ) : ℂ) * I with hz
  have hzρ : z - ρ = δ + s * I := by
    rw [hz, hρ]; push_cast; ring
  have hdist : dist z ρ ≤ ε / 2 := by
    rw [dist_eq_norm, hzρ]
    calc ‖(δ : ℂ) + s * I‖ ≤ ‖(δ : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
      _ = |δ| + |s| := by simp
      _ ≤ ε / 2 := by rw [abs_of_pos hδ]; linarith
  have hlo_158 : z ∈ Metric.closedBall ρ (ε / 2) := Metric.mem_closedBall.mpr hdist
  have h_loc_14058 := hKsub hlo_158
  have eva_108 : z - ρ ≠ 0 := by
    rw [hzρ]; intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hloc : D.fn k =ᶠ[nhds z] fun w => (w - ρ) ^ m * g w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h_loc_14058] with w hw
    simpa [smul_eq_mul] using (hball w hw).1
  have h_ne_zero_105 := hball z h_loc_14058
  have exh_100 : logDeriv (D.fn k) z = (m : ℂ) / (z - ρ) + logDeriv g z := by
    rw [logDeriv_apply, hloc.deriv_eq, hloc.self_of_nhds, ← logDeriv_apply]
    rw [show (fun w => (w - ρ) ^ m * g w) = (fun w => (w - ρ) ^ m) * g from rfl,
      logDeriv_mul (f := fun w => (w - ρ) ^ m) z (pow_ne_zero _ eva_108) h_ne_zero_105.2.2
      (by fun_prop) h_ne_zero_105.2.1.differentiableAt]
    rw [logDeriv_fun_pow (f := fun w => w - ρ) (by fun_prop)]
    congr 1
    rw [logDeriv_apply]
    simp [deriv_sub_const]
    field_simp
  have twisted_real_part_cosine_bound : ((m : ℂ) / (z - ρ)).re = (m : ℝ) * (δ / (δ ^ 2 + s ^ 2)) := by
    rw [hzρ, Complex.div_re]
    simp [Complex.normSq_apply]
    ring
  have hw : D.weighted_norm_mul_le k δ (t0 + s) = (logDeriv (D.fn k) z).re := rfl
  rw [hw, exh_100, Complex.add_re, twisted_real_part_cosine_bound, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (hM z hlo_158)

end ExtendedRiemannHypothesis_1.AnalyticMeasure_2
