import P.SpecializationAtMarkedPoint_M45110

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1.Log_1.MeromorphicFunction_1

variable {M : ℕ}

theorem mem_of_proportional {S : Set (Space_1 M)} (hS0 : (0 : Space_1 M) ∉ S)
    (h_mem_2445 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {u v : Space_1 M} (hu : u ∈ S) (wed_100 : v ≠ 0)
    (huv : ∀ i j, u i * v j = u j * v i) : v ∈ S := by
  have hu0 : u ≠ 0 := fun h => hS0 (h ▸ hu)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra szp_100
    exact hu0 (funext fun i => not_not.1 fun h => szp_100 ⟨i, h⟩)
  have h_loc_18471 : v i ≠ 0 := by
    intro h_loc_18471
    apply wed_100
    funext j
    have h := huv i j
    rw [h_loc_18471, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hi
  have heq : v = (v i / u i) • u := by
    funext j
    have h := huv i j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h
  rw [heq]
  exact h_mem_2445 u hu _ (div_ne_zero h_loc_18471 hi)

theorem exists_differentiable_factor {S : Set (Space_1 M)} (hS0 : (0 : Space_1 M) ∉ S)
    (h_mem_2445 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {F : ℂ → Space_1 M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (h_mem_2241 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S)
    (hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → Space_1 M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i) (h0 : F 0 ≠ 0)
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
  have h_loc_12753 : ∀ z ∈ ball (0 : ℂ) r,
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
    have h_loc_11508 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨E, hlo_107, h_mem_1776, h_loc_7140⟩ := hloc z (hsub h_loc_11508)
    have mem_bot_of_is_algebraic : ContinuousAt g z := (hga z h_loc_11508).continuousAt
    have exi_115 : ∀ i j, ∀ᶠ z' in 𝓝[≠] z, E z' i * g z' j - E z' j * g z' i = 0 := by
      intro i j
      filter_upwards [h_loc_12753 z hz, nhdsWithin_le_nhds h_loc_7140] with z' hz' hrel
      obtain ⟨he, eva_108, -⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => eva_108 (by rw [he, hP, zero_smul])
      have h1 := hrel i j
      rw [he] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : P z' * (E z' i * g z' j - E z' j * g z' i) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left hP
    refine mem_of_proportional hS0 h_mem_2445 h_mem_1776 (hgne ⟨z, h_loc_11508⟩) fun i j => ?_
    have hc : ContinuousAt (fun z' => E z' i * g z' j - E z' j * g z' i) z := by
      have h_loc_24041 : ContinuousAt (fun z' => E z' i) z := (continuous_apply i).continuousAt.comp hlo_107
      have h_loc_1884 : ContinuousAt (fun z' => E z' j) z := (continuous_apply j).continuousAt.comp hlo_107
      have hgi : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp mem_bot_of_is_algebraic
      have h_ne_zero_181 : ContinuousAt (fun z' => g z' j) z := (continuous_apply j).continuousAt.comp mem_bot_of_is_algebraic
      exact (h_loc_24041.mul h_ne_zero_181).sub (h_loc_1884.mul hgi)
    have hT : Tendsto (fun z' => E z' i * g z' j - E z' j * g z' i) (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm (exi_115 i j))
    have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hT
    exact sub_eq_zero.1 this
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
      filter_upwards [h_loc_12753 z hz, hgi] with z' hz' h_loc_19695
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

end w_arith.Hyperbolic_1.Log_1.MeromorphicFunction_1
