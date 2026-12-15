import P.ProjectiveKobayashiChain_M18323

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1.punctured_ball_power_parametrization

variable {N M : ℕ}

theorem exists_differentiable_factor {S : Set (Space_1 M)} (hS : bounded_height_set S) {F : ℂ → Space_1 M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (h_mem_2241 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S) (h0 : F 0 ≠ 0)
    {r : ℝ} (hr1 : r < 1) :
    ∃ G : ℂ → Space_1 M, DifferentiableOn ℂ G (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, G z ∈ S) ∧
      ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G z = c • F z := by
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hnz : ∀ u ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] u, F z ≠ 0 := by
    intro u hu
    refine (hFa u hu).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun exi_115 => h0 ?_
    exact hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hu exi_115
      (mem_ball_self one_pos)
  have h_loc_23375 : MeromorphicOn F (closedBall 0 r) := fun z hz => (hFa z (hsub hz)).meromorphicAt
  have htop : ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt F u ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨z, hz⟩ := (htop.and (hnz u (hsub u.2))).exists
    exact hz.2 hz.1
  obtain ⟨g, hga, hgne, h_loc_14390⟩ := h_loc_23375.extract_zeros_poles htop
    ((MeromorphicOn.divisor F (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))
  set P : ℂ → ℂ := ∏ᶠ u, (fun x => x - u) ^ MeromorphicOn.divisor F (closedBall (0 : ℂ) r) u
  have hloc : ∀ z ∈ ball (0 : ℂ) r,
      ∀ᶠ z' in 𝓝[≠] z, F z' = P z' • g z' ∧ F z' ≠ 0 ∧ F z' ∈ insert 0 S := by
    intro z hz
    have h_loc_11508 := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin.1 h_loc_14390) z h_loc_11508
    rw [disjoint_principal_right] at h1
    have h2 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ ball (0 : ℂ) r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [h1, h2, hnz z (hsub h_loc_11508)] with z' h_loc_21736 h2' h_loc_24669
    refine ⟨?_, h_loc_24669, h_mem_2241 z' (hsub (ball_subset_closedBall h2'))⟩
    by_contra eva_108
    exact h_loc_21736 ⟨ball_subset_closedBall h2', eva_108⟩
  refine ⟨g, fun z hz =>
    (hga z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro z hz
    have exi_115 : ∀ᶠ z' in 𝓝[≠] z, g z' ∈ insert 0 S := by
      filter_upwards [hloc z hz] with z' hz'
      obtain ⟨he, eva_108, combine_arithmetic_bounds⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => eva_108 (by rw [he, hP, zero_smul])
      have := hS.2.2 _ (combine_arithmetic_bounds.resolve_left eva_108) (P z')⁻¹ (inv_ne_zero hP)
      rw [he, smul_smul, inv_mul_cancel₀ hP, one_smul] at this
      exact Or.inr this
    have nonvanishing_on_closed_ball_of_frequently : g z ∈ insert 0 S := hS.2.1.mem_of_tendsto
      ((hga z (ball_subset_closedBall hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) exi_115
    exact nonvanishing_on_closed_ball_of_frequently.resolve_left (hgne ⟨z, ball_subset_closedBall hz⟩)
  · intro z hz h_loc_4150
    have h_loc_11508 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨i, hi⟩ : ∃ i, g z i ≠ 0 := by
      by_contra szp_100
      exact hgne ⟨z, h_loc_11508⟩ (funext fun i => not_not.1 fun h => szp_100 ⟨i, h⟩)
    have mem_bot_of_is_algebraic : ContinuousAt g z := (hga z h_loc_11508).continuousAt
    have hFc : ContinuousAt F z := (hFa z (hsub h_loc_11508)).continuousAt
    have h_cont_65 : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp mem_bot_of_is_algebraic
    have h_cont_2 : ContinuousAt (fun z' => F z' i) z := (continuous_apply i).continuousAt.comp hFc
    have hgi : ∀ᶠ z' in 𝓝[≠] z, g z' i ≠ 0 := nhdsWithin_le_nhds (h_cont_65.eventually_ne hi)
    set μ : ℂ := F z i / g z i with h_arg_11858
    have hT : Tendsto (fun z' => (F z' i / g z' i) • g z') (𝓝[≠] z) (𝓝 (μ • g z)) :=
      ((h_cont_2.div h_cont_65 hi).smul mem_bot_of_is_algebraic).tendsto.mono_left nhdsWithin_le_nhds
    have hT' : Tendsto F (𝓝[≠] z) (𝓝 (μ • g z)) := by
      refine Tendsto.congr' ?_ hT
      filter_upwards [hloc z hz, hgi] with z' hz' h_loc_19695
      have he := hz'.1
      have h1 : F z' i = P z' * g z' i := by rw [he]; rfl
      show (F z' i / g z' i) • g z' = F z'
      rw [h1, mul_div_assoc, div_self h_loc_19695, mul_one, he]
    have h_lt_1145 : F z = μ • g z :=
      tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT'
    have hμ : μ ≠ 0 := by
      intro hμ
      apply h_loc_4150
      rw [h_lt_1145, hμ, zero_smul]
    exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [h_lt_1145, smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩

end w_arith.Hyperbolic_1.punctured_ball_power_parametrization
