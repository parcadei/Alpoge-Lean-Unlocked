import Mathlib

namespace w_arith.Roth_1.Positivity_1

open Filter Topology

theorem eventually_zero_of_nonvanishing_factor {μ : ℝ → ℝ} {P : ℝ → ℝ → ℂ} {x₀ : ℝ}
    (hμ : ContinuousAt μ x₀) (hP : ContinuousAt (Function.uncurry P) (x₀, 0))
    (hP0 : P x₀ 0 ≠ 0) (scaled_root_bound : ∀ᶠ x in 𝓝 x₀, μ x = 0 ∨ P x (μ x) = 0) (h0 : μ x₀ = 0) :
    ∀ᶠ x in 𝓝 x₀, μ x = 0 := by
  have h1 : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), Function.uncurry P q ≠ 0 := hP.eventually_ne hP0
  have h2 : ContinuousAt (fun x => (x, μ x)) x₀ := continuousAt_id.prodMk hμ
  have h3 : Tendsto (fun x => (x, μ x)) (𝓝 x₀) (𝓝 (x₀, 0)) := by
    simpa [h0] using h2.tendsto
  filter_upwards [h3.eventually h1, scaled_root_bound] with x hx hr
  exact hr.resolve_right hx

theorem eventual_root_bound {μ : ℝ → ℝ} {P : ℝ → ℝ → ℂ} {X : ℝ}
    (hμ : ContinuousOn μ (Set.Ioi X))
    (hP : ∀ x, X < x → ContinuousAt (Function.uncurry P) (x, 0))
    (hP0 : ∀ x, X < x → P x 0 ≠ 0) (scaled_root_bound : ∀ x, X < x → μ x = 0 ∨ P x (μ x) = 0)
    (exi_115 : ∀ᶠ x in atTop, 0 ≤ μ x) {x : ℝ} (hx : X < x) : 0 ≤ μ x := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 exi_115
  set b := max b₀ x with h_arg_11181
  have hxb : x ≤ b := le_max_right _ _
  set S : Set ℝ := Set.Icc x b ∩ μ ⁻¹' Set.Ici 0 with h_arg_6805
  have hsub : Set.Icc x b ⊆ Set.Ioi X := fun y hy => lt_of_lt_of_le hx hy.1
  have hS_closed : IsClosed S :=
    (hμ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h_le_3715 : b ∈ S := ⟨⟨hxb, le_rfl⟩, hb₀ b (le_max_left _ _)⟩
  have hbdd : BddBelow S := ⟨x, fun y hy => hy.1.1⟩
  have hz : sInf S ∈ S := hS_closed.csInf_mem ⟨b, h_le_3715⟩ hbdd
  set z := sInf S with h_arg_4264
  have hxz : x < z := by
    rcases hz.1.1.eq_or_lt with h | h
    · exfalso
      have : 0 ≤ μ z := hz.2
      rw [← h] at this
      linarith
    · exact h
  have hlt : ∀ y, x ≤ y → y < z → μ y < 0 := by
    intro y hxy hyz
    by_contra hy
    push_neg at hy
    have hyS : y ∈ S := ⟨⟨hxy, hyz.le.trans hz.1.2⟩, hy⟩
    exact absurd (csInf_le hbdd hyS) (not_le.2 hyz)
  have h_loc_21766 : X < z := hx.trans hxz
  have hnhds : Set.Ioi X ∈ 𝓝 z := isOpen_Ioi.mem_nhds h_loc_21766
  have h_loc_16723 : ContinuousAt μ z := hμ.continuousAt hnhds
  have h_loc_19040 : ∀ᶠ y in 𝓝 z, 0 ≤ μ y := by
    rcases (show (0 : ℝ) ≤ μ z from hz.2).eq_or_lt with h | h
    · have hr : ∀ᶠ y in 𝓝 z, μ y = 0 ∨ P y (μ y) = 0 := by
        filter_upwards [hnhds] with y hy
        exact scaled_root_bound y hy
      filter_upwards [eventually_zero_of_nonvanishing_factor h_loc_16723 (hP z h_loc_21766) (hP0 z h_loc_21766) hr h.symm] with y hy
      exact hy.ge
    · filter_upwards [h_loc_16723.eventually (lt_mem_nhds h)] with y hy
      exact hy.le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h_loc_19040
  set y := max x (z - ε / 2) with h_arg_14383
  have hxy : x ≤ y := le_max_left _ _
  have hyz : y < z := max_lt hxz (by linarith)
  have hdist : dist y z < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · linarith
    · have : z - ε / 2 ≤ y := le_max_right _ _
      linarith
  exact absurd (hball hdist) (not_le.2 (hlt y hxy hyz))

end w_arith.Roth_1.Positivity_1
