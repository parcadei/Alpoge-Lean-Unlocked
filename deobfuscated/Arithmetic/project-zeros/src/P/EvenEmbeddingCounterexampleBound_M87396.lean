module

public import P.ExistsAevalCompatibleSpecialization_M98670
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

namespace ExtendedRiemannHypothesis_1.AnalyticMeasure_2.LogDerivativeResidue

open Complex Filter Topology

theorem tendsto_mul_log_deriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (eva_108 : analyticOrderAt f z ≠ ⊤) :
    Tendsto (fun s => (s - z) * (deriv f s / f s)) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt f z : ℂ)) := by
  obtain ⟨g, hg, h_ne_zero_105, hfg⟩ := hf.analyticOrderAt_ne_top.1 eva_108
  generalize analyticOrderNatAt f z = n at hfg ⊢
  have hlim : Tendsto (fun s => (n : ℂ) + (s - z) * (deriv g s / g s)) (𝓝[≠] z)
      (𝓝 (n : ℂ)) := by
    have hc : ContinuousAt (fun s => (n : ℂ) + (s - z) * (deriv g s / g s)) z :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
        ((hg.deriv.continuousAt).div hg.continuousAt h_ne_zero_105))
    have := hc.tendsto
    simp only [sub_self, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have exi_115 : ∀ᶠ s in 𝓝 z, f s = (s - z) ^ n * g s ∧
      deriv f s = (n : ℂ) * (s - z) ^ (n - 1) * g s + (s - z) ^ n * deriv g s ∧ g s ≠ 0 := by
    filter_upwards [hfg, hfg.eventuallyEq_nhds, hg.eventually_analyticAt,
      hg.continuousAt.eventually_ne h_ne_zero_105] with s hs hs' hgs h_loc_18752
    refine ⟨by simpa using hs, ?_, h_loc_18752⟩
    rw [hs'.deriv_eq]
    have h1 : HasDerivAt (fun w => (w - z) ^ n) ((n : ℂ) * (s - z) ^ (n - 1)) s := by
      simpa using ((hasDerivAt_id s).sub_const z).fun_pow n
    simpa [smul_eq_mul] using (h1.fun_mul hgs.differentiableAt.hasDerivAt).deriv
  filter_upwards [nhdsWithin_le_nhds exi_115, self_mem_nhdsWithin] with s hs log_height_le_of_size_bound
  obtain ⟨h1, h2, h3⟩ := hs
  have hu : s - z ≠ 0 := sub_ne_zero.2 log_height_le_of_size_bound
  have key : (s - z) * ((n : ℂ) * (s - z) ^ (n - 1) * g s + (s - z) ^ n * deriv g s) =
      (s - z) ^ n * ((n : ℂ) * g s + (s - z) * deriv g s) := by
    cases n with
    | zero => ring
    | succ m => rw [Nat.add_sub_cancel]; push_cast; ring
  have hR : (s - z) * (((n : ℂ) * (s - z) ^ (n - 1) * g s + (s - z) ^ n * deriv g s) /
      ((s - z) ^ n * g s)) = (n : ℂ) + (s - z) * (deriv g s / g s) := by
    rw [mul_div_assoc' (s - z) _ ((s - z) ^ n * g s), key,
      mul_div_mul_left _ _ (pow_ne_zero n hu), add_div, mul_div_cancel_right₀ _ h3, mul_div_assoc]
  rw [h1, h2, hR]

open scoped Classical in
theorem dirichlet_term_conj {G : Type*} [Group G] [Fintype G] (sh : G → ℕ → ℝ) (σ : G) (s : ℂ)
    (pj : ℕ × ℕ) : dirichlet_term sh σ (starRingEnd ℂ s) pj = starRingEnd ℂ (dirichlet_term sh σ s pj) := by
  unfold dirichlet_term
  split_ifs with h
  · rw [map_mul, Complex.conj_ofReal]
    congr 1
    rw [show -((pj.2 : ℂ) * starRingEnd ℂ s) = starRingEnd ℂ (-((pj.2 : ℂ) * s)) by
        simp only [map_neg, map_mul, map_natCast],
      Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne),
      Complex.conj_natCast]
  · simp

end ExtendedRiemannHypothesis_1.AnalyticMeasure_2.LogDerivativeResidue

namespace ExtendedRiemannHypothesis_1.AnalyticMeasure_2

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem even_embedding_counterexample_bound (D : FiniteComplexExpansion sh) (γ : ℝ) (σ : G) :
    D.exists_aeval_compatible_specialization (-γ) σ = starRingEnd ℂ (D.exists_aeval_compatible_specialization γ σ) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ s, g s = ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun s => ∏ k, D.fn k s := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℂ → ℂ,
      N = fun s => ∑ k, D.coef σ k * (deriv (D.fn k) s * ∏ j ∈ Finset.univ.erase k, D.fn j s) :=
    ⟨_, rfl⟩
  set ρ : ℂ := 1 / 2 + γ * I with hρ
  have h_loc_19504 : (1 / 2 + ((-γ : ℝ) : ℂ) * I) = starRingEnd ℂ ρ := by
    simp only [hρ, map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast; ring
  have han : ∀ k z, AnalyticAt ℂ (D.fn k) z := fun k z => Differentiable.analyticAt (D.exists_polynomial_of_growth k) z
  have eva_108 : ∀ k z, analyticOrderAt (D.fn k) z ≠ ⊤ := by
    intro k z htop
    rw [analyticOrderAt_eq_top] at htop
    have h0 : D.fn k = fun _ => 0 :=
      AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => han k w) (fun w _ => analyticAt_const) htop
    exact D.differential_condition_on k 2 (by norm_num) (congrFun h0 2)
  have hres : ∀ z, Tendsto (fun s => (s - z) * g s) (𝓝[≠] z)
      (𝓝 (∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) z : ℂ))) := by
    intro z
    have := tendsto_finsetSum Finset.univ fun k _ =>
      (LogDerivativeResidue.tendsto_mul_log_deriv (han k z) (eva_108 k z)).const_mul (D.coef σ k)
    refine this.congr fun s => ?_
    rw [hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h_loc_1629 : ∀ s : ℂ, 1 < s.re → g (starRingEnd ℂ s) = starRingEnd ℂ (g s) := by
    intro s hs
    have h1 := D.specializes_to_endomorphism_polynomial σ s hs
    have h2 := D.specializes_to_endomorphism_polynomial σ (starRingEnd ℂ s) (by simpa using hs)
    rw [← hg] at h1 h2
    have h3 : HasSum (dirichlet_term sh σ (starRingEnd ℂ s))
        (starRingEnd ℂ (1 / ((Fintype.card G : ℂ) * (s - 1)) - g s)) := by
      have := Complex.hasSum_conj'.2 h1
      convert this using 1
      funext pj
      exact LogDerivativeResidue.dirichlet_term_conj sh σ s pj
    have e := h2.unique h3
    have hc : starRingEnd ℂ (1 / ((Fintype.card G : ℂ) * (s - 1))) =
        1 / ((Fintype.card G : ℂ) * (starRingEnd ℂ s - 1)) := by
      simp only [map_div₀, map_one, map_mul, map_natCast, map_sub]
    rw [map_sub, hc] at e
    exact sub_right_injective e
  have h_loc_86 : ∀ s, (∀ k, D.fn k s ≠ 0) → N s = g s * P s := by
    intro s h
    rw [hN, hP]
    beta_reduce
    rw [hg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j => D.fn j s) (Finset.mem_univ k)]
    calc _ = D.coef σ k * (deriv (D.fn k) s / D.fn k s * D.fn k s) *
          ∏ j ∈ Finset.univ.erase k, D.fn j s := by rw [div_mul_cancel₀ _ (h k)]; ring
      _ = _ := by ring
  have h_loc_13041 : Differentiable ℂ P := by
    rw [hP]; exact Differentiable.fun_finsetProd fun k _ => D.exists_polynomial_of_growth k
  have h_loc_1758 : Differentiable ℂ N := by
    rw [hN]
    refine Differentiable.fun_sum fun k _ => (differentiable_const _).mul ?_
    exact Differentiable.mul (fun z => ((han k z).deriv).differentiableAt)
      (Differentiable.fun_finsetProd fun j _ => D.exists_polynomial_of_growth j)
  have hR : ∀ F : ℂ → ℂ, Differentiable ℂ F →
      Differentiable ℂ (fun s => starRingEnd ℂ (F (starRingEnd ℂ s))) := by
    intro F hF z
    have := DifferentiableAt.conj_conj (hF (starRingEnd ℂ z))
    simpa [Function.comp_def] using this
  have hF : (fun s => starRingEnd ℂ (N (starRingEnd ℂ s)) * P s) =
      (fun s => N s * starRingEnd ℂ (P (starRingEnd ℂ s))) := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (2 : ℂ))
      (fun z _ => Differentiable.analyticAt ((hR N h_loc_1758).mul h_loc_13041) z)
      (fun z _ => Differentiable.analyticAt (h_loc_1758.mul (hR P h_loc_13041)) z) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    have hs' : 1 < (starRingEnd ℂ s).re := by simpa using hs
    rw [h_loc_86 s fun k => D.differential_condition_on k s (by linarith),
      h_loc_86 (starRingEnd ℂ s) fun k => D.differential_condition_on k _ (by linarith), h_loc_1629 s hs, map_mul,
      Complex.conj_conj]
    ring
  have hnz : ∀ z, ∀ᶠ s in 𝓝[≠] z, ∀ k, D.fn k s ≠ 0 := fun z =>
    Filter.eventually_all.2 fun k =>
      ((han k z).eventually_eq_zero_or_eventually_ne_zero).resolve_left
        fun h => eva_108 k z (analyticOrderAt_eq_top.2 h)
  have htc : Tendsto (starRingEnd ℂ) (𝓝[≠] (starRingEnd ℂ ρ)) (𝓝[≠] ρ) := by
    have := (Complex.continuous_conj.continuousWithinAt (s := {starRingEnd ℂ ρ}ᶜ)
      (x := starRingEnd ℂ ρ)).tendsto_nhdsWithin (t := {ρ}ᶜ) (fun w hw h => hw (by
        rw [Set.mem_singleton_iff] at h ⊢; rw [← h, Complex.conj_conj]))
    rwa [Complex.conj_conj] at this
  have h_ne_225 : ∀ᶠ s in 𝓝[≠] (starRingEnd ℂ ρ), g s = starRingEnd ℂ (g (starRingEnd ℂ s)) := by
    filter_upwards [hnz (starRingEnd ℂ ρ), htc.eventually (hnz ρ)] with s h1 h2
    have e := congrFun hF s
    rw [h_loc_86 s h1, h_loc_86 (starRingEnd ℂ s) h2, map_mul] at e
    have hp1 : P s ≠ 0 := by rw [hP]; exact Finset.prod_ne_zero_iff.2 fun k _ => h1 k
    have hp2 : starRingEnd ℂ (P (starRingEnd ℂ s)) ≠ 0 := by
      rw [map_ne_zero, hP]; exact Finset.prod_ne_zero_iff.2 fun k _ => h2 k
    have hz : (g s - starRingEnd ℂ (g (starRingEnd ℂ s))) *
        (P s * starRingEnd ℂ (P (starRingEnd ℂ s))) = 0 := by linear_combination -e
    exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right (mul_ne_zero hp1 hp2))
  have T1 := hres (starRingEnd ℂ ρ)
  have adjoint_translation_formula : Tendsto (fun s => (s - starRingEnd ℂ ρ) * g s) (𝓝[≠] (starRingEnd ℂ ρ))
      (𝓝 (starRingEnd ℂ (∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) ρ : ℂ)))) := by
    have := (Complex.continuous_conj.tendsto _).comp ((hres ρ).comp htc)
    refine this.congr' ?_
    filter_upwards [h_ne_225] with s hs
    simp only [Function.comp_apply, map_mul, map_sub, Complex.conj_conj]
    rw [hs]
  have e := tendsto_nhds_unique T1 adjoint_translation_formula
  unfold FiniteComplexExpansion.exists_aeval_compatible_specialization
  rw [h_loc_19504]
  exact e

end ExtendedRiemannHypothesis_1.AnalyticMeasure_2
