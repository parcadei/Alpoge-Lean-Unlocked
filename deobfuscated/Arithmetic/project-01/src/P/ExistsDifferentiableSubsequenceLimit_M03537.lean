import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.exists_subseq_tendsto_differentiable_germ

private lemma locally_uniform_subsequence {α : Type} [TopologicalSpace α] {F : ℕ → α → ℂ}
    {f : α → ℂ} {s : Set α} (h : TendstoLocallyUniformlyOn F f atTop s) {τ : ℕ → ℕ}
    (hτ : StrictMono τ) : TendstoLocallyUniformlyOn (fun k => F (τ k)) f atTop s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  obtain ⟨t, ht, exi_115⟩ := h ε hε x hx
  exact ⟨t, ht, hτ.tendsto_atTop.eventually exi_115⟩

private def toSpace_1 (z : ℂ) : Space_1 1 := fun _ => z

private lemma continuous_coordinate_map : Continuous toSpace_1 := continuous_pi fun _ => continuous_id

private lemma differentiable_coordinate_map : Differentiable ℂ toSpace_1 :=
  differentiable_pi.2 fun _ => differentiable_id

private lemma norm_sub_eq_norm_sub_at_zero (w w' : Space_1 1) : ‖w' - w‖ = ‖w' 0 - w 0‖ := by
  have : ∀ v : Space_1 1, ‖v‖ = ‖v 0‖ := fun v => by
    simp [Pi.norm_def]
  simpa using this (w' - w)

theorem exists_differentiable_subsequence_limit (hH : analytic_map_measure_condition) {Ω : Set ℂ} (h_mem_2487 : IsOpen Ω)
    (G : ℕ → ℂ → ℂ)
    (hG : ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball y s) ∧
      ∀ z ∈ ball y s, ‖G k z‖ ≤ b) :
    ∃ (L : ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ L Ω ∧
      TendstoLocallyUniformlyOn (fun k => G (σ k)) L atTop Ω := by
  set p : Space_1 1 → ℂ := fun w => w 0
  have hpc : Continuous p := continuous_apply 0
  have hpd : Differentiable ℂ p := differentiable_apply 0
  have h_loc_12475 : IsOpen (p ⁻¹' Ω) := h_mem_2487.preimage hpc
  have hball : ∀ (w : Space_1 1) (s : ℝ), MapsTo p (ball w s) (ball (w 0) s) := by
    intro w s w' hw'
    simp only [mem_ball, dist_eq_norm] at hw' ⊢
    rwa [norm_sub_eq_norm_sub_at_zero w w'] at hw'
  obtain ⟨g, σ, hσ, hgd, hgt⟩ := (hH 1 (p ⁻¹' Ω) h_loc_12475).2 (fun k w => G k (w 0)) (by
    intro w hw
    obtain ⟨s, hs, b, exi_115⟩ := hG (w 0) hw
    refine ⟨s, hs, b, exi_115.mono fun k hk => ⟨?_, fun z hz => hk.2 _ (hball w s hz)⟩⟩
    exact hk.1.comp hpd.differentiableOn (hball w s))
  have hmaps : MapsTo toSpace_1 Ω (p ⁻¹' Ω) := fun z hz => hz
  refine ⟨g ∘ toSpace_1, σ, hσ, hgd.comp differentiable_coordinate_map.differentiableOn hmaps, ?_⟩
  exact hgt.comp toSpace_1 hmaps continuous_coordinate_map.continuousOn

theorem exists_locally_uniform_subsequence (hH : analytic_map_measure_condition) {N : ℕ} {Ω : Set ℂ} (h_mem_2487 : IsOpen Ω)
    (G : ℕ → ℂ → Space_1 N)
    (hG : ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball y s) ∧
      ∀ z ∈ ball y s, ‖G k z‖ ≤ b) :
    ∃ (L : ℂ → Space_1 N) (σ : ℕ → ℕ), StrictMono σ ∧ DifferentiableOn ℂ L Ω ∧
      TendstoLocallyUniformlyOn (fun k => G (σ k)) L atTop Ω := by
  have key : ∀ T : Finset (Fin N), ∃ (L : ℂ → Space_1 N) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ i ∈ T,
      DifferentiableOn ℂ (fun z => L z i) Ω ∧
        TendstoLocallyUniformlyOn (fun k z => G (σ k) z i) (fun z => L z i) atTop Ω := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, id, strictMono_id, by simp⟩
    | @insert a T ha ih =>
      obtain ⟨L, σ, hσ, hL⟩ := ih
      obtain ⟨L', τ, hτ, h_le_8710, h_arg_3182⟩ := exists_differentiable_subsequence_limit hH h_mem_2487
        (fun k z => G (σ k) z a) (by
          intro y hy
          obtain ⟨s, hs, b, exi_115⟩ := hG y hy
          refine ⟨s, hs, b, (hσ.tendsto_atTop.eventually exi_115).mono fun k hk => ⟨?_, fun z hz => ?_⟩⟩
          · exact differentiableOn_pi.1 hk.1 a
          · exact (norm_le_pi_norm (G (σ k) z) a).trans (hk.2 z hz))
      refine ⟨fun z => Function.update (L z) a (L' z), σ ∘ τ, hσ.comp hτ, ?_⟩
      intro i hi
      by_cases hia : i = a
      · subst hia
        simp only [Function.update_self]
        exact ⟨h_le_8710, h_arg_3182⟩
      · have h_mem_2404 : i ∈ T := by
          rcases Finset.mem_insert.1 hi with h | h
          · exact absurd h hia
          · exact h
        simp only [Function.update_of_ne hia]
        exact ⟨(hL i h_mem_2404).1, locally_uniform_subsequence (hL i h_mem_2404).2 hτ⟩
  obtain ⟨L, σ, hσ, hL⟩ := key Finset.univ
  refine ⟨L, σ, hσ, differentiableOn_pi.2 fun i => (hL i (Finset.mem_univ i)).1, ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hi : ∀ i : Fin N, ∃ t ∈ 𝓝[Ω] x, ∀ᶠ n in atTop, ∀ y ∈ t, dist (L y i) (G (σ n) y i) < ε :=
    fun i => Metric.tendstoLocallyUniformlyOn_iff.1 (hL i (Finset.mem_univ i)).2 ε hε x hx
  choose t ht exi_115 using hi
  refine ⟨⋂ i, t i, Filter.iInter_mem.2 ht, ?_⟩
  filter_upwards [Filter.eventually_all.2 exi_115] with n hn y hy
  rw [dist_pi_lt_iff hε]
  exact fun i => hn i y (mem_iInter.1 hy i)

end w_arith.Hyperbolic_1.exists_subseq_tendsto_differentiable_germ
