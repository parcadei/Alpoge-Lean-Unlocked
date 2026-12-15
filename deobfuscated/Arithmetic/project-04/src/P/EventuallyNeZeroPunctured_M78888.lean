import P.HyperbolicBoundNonneg_M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {n : ℕ}

theorem eventually_ne_zero_punctured_2 {η : ℂ → ℂ} {R : ℝ} (hη : DifferentiableOn ℂ η (ball 0 R)) {t₀ : ℂ}
    (h₀ : t₀ ∈ ball (0 : ℂ) R) (eva_108 : η t₀ ≠ 0) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) : ∀ᶠ s in 𝓝[≠] t, η s ≠ 0 := by
  have ha : AnalyticOnNhd ℂ η (ball 0 R) := hη.analyticOnNhd isOpen_ball
  rcases (ha t ht).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected ht h h₀) eva_108
  · exact h

theorem exists_uniform_nonzero_direction {O : Set (Space_1 n)} {h : Space_1 n → ℂ} (hO : IsOpen O) (hh : DifferentiableOn ℂ h O)
    {ξ : Space_1 n} (hξ : ξ ∈ O) (eva_108 : ∃ᶠ z in 𝓝 ξ, h z ≠ 0) : ∃ v : Space_1 n, ∃ ρ > (0 : ℝ), ∀ z ∈ closedBall ξ ρ,
      (∀ t ∈ ball (0 : ℂ) 2, z + t • v ∈ O) ∧ ∀ t ∈ sphere (0 : ℂ) 1, h (z + t • v) ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO ξ hξ
  obtain ⟨z₀, hz₀, h_arg_6063⟩ := (eva_108.and_eventually (ball_mem_nhds ξ (by positivity : 0 < ε / 4))).exists
  set w := z₀ - ξ with hw
  have hwn : ‖w‖ < ε / 4 := by simpa [hw, dist_eq_norm] using h_arg_6063
  have hmem : ∀ z ∈ ball ξ (ε / 2), ∀ t ∈ ball (0 : ℂ) 2, z + t • w ∈ O := by
    intro z hz t ht
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [mem_ball_iff_norm] at hz
    rw [mem_ball_zero_iff] at ht
    calc ‖z + t • w - ξ‖ = ‖(z - ξ) + t • w‖ := by congr 1; abel
      _ ≤ ‖z - ξ‖ + ‖t‖ * ‖w‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < ε := by nlinarith [norm_nonneg t, norm_nonneg w]
  have h_loc_11991 : ξ ∈ ball ξ (ε / 2) := mem_ball_self (by positivity)
  have hη : DifferentiableOn ℂ (fun t : ℂ => h (ξ + t • w)) (ball 0 2) :=
    hh.comp (by fun_prop) fun t ht => hmem ξ h_loc_11991 t ht
  have exi_115 := eventually_ne_zero_punctured_2 hη (t₀ := 1) (by simp) (by simpa [hw] using hz₀) (t := 0) (by simp)
  obtain ⟨δ', prime_measure_eq_3, hsub⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 exi_115)
  set δ : ℝ := min 1 (δ' / 2) with hδ
  have prime_bound_le : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ < δ' := (min_le_right _ _).trans_lt (by linarith)
  have aev_102 : ∀ t ∈ ball (0 : ℂ) 2, t * δ ∈ ball (0 : ℂ) 2 := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg prime_bound_le.le]
    nlinarith [norm_nonneg t]
  have h_loc_16330 : ∀ᶠ z in 𝓝 ξ, ∀ t ∈ sphere (0 : ℂ) 1, h (z + t • (δ : ℂ) • w) ≠ 0 := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun t ht => ?_
    have mem_base_of_mem_dvr_localizations : ‖t‖ = 1 := mem_sphere_zero_iff_norm.1 ht
    have hn : ‖t * δ‖ = δ := by rw [norm_mul, mem_base_of_mem_dvr_localizations, one_mul, Complex.norm_real, Real.norm_of_nonneg prime_bound_le.le]
    have combine_arithmetic_bounds : ξ + t • (δ : ℂ) • w ∈ O := by
      rw [smul_smul]
      exact hmem ξ h_loc_11991 _ (aev_102 t (by simp [mem_base_of_mem_dvr_localizations]))
    have hc : ContinuousAt (fun p : Space_1 n × ℂ => h (p.1 + p.2 • (δ : ℂ) • w)) (ξ, t) :=
      ContinuousAt.comp (f := fun p : Space_1 n × ℂ => p.1 + p.2 • (δ : ℂ) • w)
        (hh.continuousOn.continuousAt (hO.mem_nhds combine_arithmetic_bounds)) (by fun_prop)
    refine hc.eventually_ne ?_
    have h0 : t * δ ≠ 0 := by rw [← norm_pos_iff, hn]; exact prime_bound_le
    simpa only [smul_smul] using hsub (t * δ) (by rw [mem_ball_zero_iff, hn]; exact hδ2) h0
  obtain ⟨ρ, hρ, h_arg_7568⟩ := nhds_basis_closedBall.eventually_iff.1
    (h_loc_16330.and (ball_mem_nhds ξ (by positivity : 0 < ε / 2)))
  refine ⟨(δ : ℂ) • w, ρ, hρ, fun z hz => ⟨fun t ht => ?_, (h_arg_7568 hz).1⟩⟩
  rw [smul_smul]
  exact hmem z (h_arg_7568 hz).2 _ (aev_102 t ht)

theorem lintegral_translate_line {G : Space_1 n → ℝ≥0∞} (hG : Measurable G) (v : Space_1 n) (D : Set ℂ) :
    ∫⁻ z, ∫⁻ t in D, G (z + t • v) = volume D * ∫⁻ z, G z := by
  have hm : Measurable (Function.uncurry fun (z : Space_1 n) (t : ℂ) => G (z + t • v)) :=
    hG.comp (by fun_prop : Continuous fun p : Space_1 n × ℂ => p.1 + p.2 • v).measurable
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp only [lintegral_add_right_eq_self, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [mul_comm]

theorem ae_line_integral_finite {G : Space_1 n → ℝ≥0∞} (hG : Measurable G) (hfin : ∫⁻ z, G z < ⊤)
    (v : Space_1 n) (R : ℝ) : ∀ᵐ z, ∫⁻ t in ball (0 : ℂ) R, G (z + t • v) < ⊤ := by
  have hm : Measurable (Function.uncurry fun (z : Space_1 n) (t : ℂ) => G (z + t • v)) :=
    hG.comp (by fun_prop : Continuous fun p : Space_1 n × ℂ => p.1 + p.2 • v).measurable
  refine ae_lt_top hm.lintegral_prod_right ?_
  rw [lintegral_translate_line hG]
  exact ENNReal.mul_ne_top measure_ball_lt_top.ne hfin.ne

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
