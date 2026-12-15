import P.ModelLiftingPrinciples_M96740
import P.ContinuityCondition_M08882

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

theorem growth_exponent_unique {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ} (ha : complex_pullback_growth_condition σ φ a) (hb : complex_pullback_growth_condition σ φ b) :
    a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra eva_108
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 eva_108)
  have hsq : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_norm.pow 2).tendsto' (0 : ℂ) 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
  have exh_100 := (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp hsq)).const_mul_atTop hpos
  obtain ⟨s, h₁, h₂, h₃⟩ := (hc.and (hc'.and (exh_100.eventually_gt_atTop (c + c')))).exists
  simp only [Function.comp, ← abs_mul] at h₃
  rw [abs_le] at h₁ h₂
  have : |(a - b) * Real.log (‖s‖ ^ 2)| ≤ c + c' := abs_le.2 ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩
  exact absurd h₃ (not_lt.2 this)

theorem continuity_of_monotone_normalization (roots : analytic_function_condition_3) (frame : frame_nonempty_of_pos) (edges : analytic_extension_condition_5) (pull : subadditive_functional_transfer)
    (good : analytic_differentiability_condition_7) (mono : analytic_derivative_regular) (one : analytic_continuity_bound) : continuity_condition_2 := by
  intro n k d X _ U y ψ θ hk entry_bound_and_exists_pullback hU hy hg hm
  rcases U.Ω.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · refine one n k d X U y ψ θ hk entry_bound_and_exists_pullback hU hy hg fun σ hσ => ?_
    obtain ⟨s, -, hs⟩ := hσ.1.exists
    simp [h0] at hs
  obtain ⟨R⟩ := roots (d + 2)
  obtain ⟨S⟩ := frame k (d + 2) hk
  choose ε hε using fun u => edges k d R S u hk
  let Q : NormalLevelSubgroup k (d + 2) := ⟨R, S, ε, hε, hk, entry_bound_and_exists_pullback⟩
  let y' : X → Num_100 k (d + 2) := fun x => ⟨y x, hg x⟩
  have hy' : Continuous y' := hy.subtype_mk _
  obtain ⟨A, Ω, hu, hr⟩ := good k d Q (y' x₀) ⟨0, hk⟩
  have hsub : U.Ω ⊆ y' ⁻¹' Ω := hU.subset_isClopen (hr.1.preimage hy') ⟨x₀, hx₀, hu⟩
  obtain ⟨A', hA'⟩ := pull _ X A y' hy'
  have key := fun σ (hσ : U.matrix_orbit_condition σ) N e u => mono k d Q A Ω _ hr (y' ∘ σ) N e u
    (hσ.1.mono fun s hs => ⟨hy'.continuousAt.comp hs.1, hsub hs.2⟩)
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => (hA' σ).2 _ ?_⟩
  · obtain ⟨N, e, u, h₁, h₂, h₃, -⟩ := (hm σ hσ).1
    rw [growth_exponent_unique ha h₃]
    exact (hA' σ).1 _ (key σ hσ N e u h₁ h₂).1
  · by_cases h : a = 0
    · obtain ⟨N, u, h₁, h₂, h₃⟩ := (hm σ hσ).2 (h ▸ ha)
      simpa only [h, h₃, and_self] using (key σ hσ N 0 u h₁ h₂).2
    · obtain ⟨N, e, u, h₁, h₂, -, h₄⟩ := (hm σ hσ).1
      have h' : ¬(e = 0 ∧ (u 0).RelatedMatrixImages) := fun h' => h (growth_exponent_unique ha (h₄ h'.1 h'.2))
      simpa only [h, h'] using (key σ hσ N e u h₁ h₂).2

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
