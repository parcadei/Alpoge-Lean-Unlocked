import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.AnalyticConeLimits

open w_arith.Hyperbolic_1

variable {N n : ℕ}

private lemma frequently_mem_closed_unit_ball {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∃ᶠ t in 𝓝[≠] z, t ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ closedBall (0 : ℂ) 1, w ≠ z := by
    by_cases h : z = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨0, by simp, Ne.symm h⟩
  let f : ℝ → ℂ := fun s => (1 - s) • z + s • w
  have hf : Continuous f := by fun_prop
  have eq_zero_of_rat_mul_integral : f 0 = z := by simp [f]
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, f s ∈ closedBall (0 : ℂ) 1 ∧ f s ≠ z := by
    intro s hs
    refine ⟨(convex_closedBall (0 : ℂ) 1) hz hw (by linarith [hs.2]) hs.1.le (by ring), fun h => ?_⟩
    have : s • (w - z) = 0 := by
      have : f s - z = s • (w - z) := by simp only [f]; module
      rw [← this, h, sub_self]
    rcases smul_eq_zero.1 this with h1 | h1
    · exact hs.1.ne' h1
    · exact hwz (sub_eq_zero.1 h1)
  have exi_115 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, exi_115.mono fun s hs => (hmem s hs).2⟩
    rw [← eq_zero_of_rat_mul_integral]
    exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.frequently (exi_115.mono fun s hs => (hmem s hs).1).frequently

private lemma continuous_inner_product_bound {k : ℕ} : Continuous fun B : Fin k → Space_1 N => sum_100 B := by
  unfold sum_100
  refine continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : Fin k → Space_1 N => star (x a) ⬝ᵥ x b
  exact Continuous.dotProduct (by fun_prop) (by fun_prop)

theorem analytic_lift_on_closed_ball (h_loc_12706 : PrimeFamilyEstimates) (C : Cone N n) {X : ℂ → Space_1 N} {B : ℂ → Fin (n + 1) → Space_1 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, C.IntegralDifferentialBasis (X z) (B z)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∀ᶠ t in 𝓝 z, C.IntegralDifferentialBasis (X t) (B t) := by
  have h_mem_816 : ∀ f : ℂ → ℂ, AnalyticAt ℂ f z → (∀ t ∈ closedBall (0 : ℂ) 1, f t = 0) → ∀ᶠ t in 𝓝 z, f t = 0 :=
    fun f hf h0 => hf.frequently_zero_iff_eventually_zero.1
      ((frequently_mem_closed_unit_ball hz).mono fun t ht => h0 t ht)
  have h_loc_15161 : ∀ i, AnalyticAt ℂ (fun t => X t i) z := analyticAt_pi_iff.1 (hX z hz)
  have h_le_6021 : ∀ a l, AnalyticAt ℂ (fun t => B t a l) z := fun a =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hB z hz) a)
  have exists_mvpolynomial_of_bivariate : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (X t) p) z := fun p => by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := ℂ) h_loc_15161 p
  have heq : ∀ j, ∀ᶠ t in 𝓝 z, MvPolynomial.eval (X t) (C.eqn j) = 0 := fun j =>
    h_mem_816 _ (exists_mvpolynomial_of_bivariate _) fun t ht => (hF t ht).1.2 j
  have htan : ∀ a j, ∀ᶠ t in 𝓝 z, prime_factors_at_chart (C.eqn j) (X t) ⬝ᵥ B t a = 0 := fun a j => by
    refine h_mem_816 _ ?_ fun t ht => (hF t ht).2.1 a j
    simp only [dotProduct, prime_factors_at_chart]
    convert Finset.analyticAt_sum Finset.univ fun i _ => (exists_mvpolynomial_of_bivariate (MvPolynomial.pderiv i (C.eqn j))).mul (h_le_6021 a i)
      using 1
    ext t
    simp [Finset.sum_apply]
  have eva_108 : ∀ᶠ t in 𝓝 z, X t ≠ 0 := (hX z hz).continuousAt.eventually_ne (hF z hz).1.1
  have h_loc_3952 : ∀ᶠ t in 𝓝 z, 0 < sum_100 (B t) :=
    continuousAt_const.eventually_lt (continuous_inner_product_bound.continuousAt.comp (hB z hz).continuousAt)
      (((h_loc_12706 N (n + 1)).1 (B z)).2.1.2 (hF z hz).2.2)
  have heq' := Filter.eventually_all.2 heq
  have h_loc_21899 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (htan a)
  filter_upwards [heq', h_loc_21899, eva_108, h_loc_3952] with t h1 h2 h3 h4
  exact ⟨⟨h3, h1⟩, h2, ((h_loc_12706 N (n + 1)).1 (B t)).2.1.1 h4⟩

end w_arith.Hyperbolic_1.AnalyticConeLimits
