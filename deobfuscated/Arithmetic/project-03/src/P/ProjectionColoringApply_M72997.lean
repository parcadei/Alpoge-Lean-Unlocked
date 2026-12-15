module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800
public import P.ResidueFactorizationEq_M44052

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.HeightOnePrimes_3
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

theorem projection_coloring_apply (σ τ₁ τ₂ : RationalShadowApproximation K) (f : RationalShadowApproximation K → ℝ) (h₁ : τ₁.A' = σ.A') (eva_108 : σ.A'.Nonempty)
    (h₂ : τ₂.A' = ∅) : RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ f = f τ₁ := by
  have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast eva_108.card_pos.ne'
  simp [RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average, h₁, h₂, hc]

theorem colored_local_height_bound (σ τ₁ τ₂ : RationalShadowApproximation K) (ε : ℝ) (hε : 0 ≤ ε) (hs : RationalShadowApproximation.SiegelGeneratorStep P A C σ τ₁ τ₂)
    (hnc : ¬ RationalShadowApproximation.finite_place_condition_at_indices P A B C σ τ₁ τ₂ ε)
    (h_loc_3226 : 0 ≤ σ.local_log_height P B C - RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ (RationalShadowApproximation.local_log_height P B C)) :
    ε * (σ.wedge_derivative_formula P B C - RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ (RationalShadowApproximation.wedge_derivative_formula P B C)) ≤
      σ.local_log_height P B C - RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ (RationalShadowApproximation.local_log_height P B C) := by
  by_contra hlt
  push Not at hlt
  by_cases hg : RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ (RationalShadowApproximation.wedge_derivative_formula P B C) < σ.wedge_derivative_formula P B C
  · exact hnc ⟨hs, hlt.le, Or.inl hg⟩
  · push Not at hg
    have : ε * (σ.wedge_derivative_formula P B C - RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ (RationalShadowApproximation.wedge_derivative_formula P B C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
    linarith

theorem shadow_increment_estimate (σ : RationalShadowApproximation K) (ε κ : ℝ) (R₀ : ℕ) (hσ : σ.approximation_threshold P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    ε * (σ.wedge_derivative_formula P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : RationalShadowApproximation K).wedge_derivative_formula P B C) <
      σ.local_log_height P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : RationalShadowApproximation K).local_log_height P B C := by
  set τ₁ : RationalShadowApproximation K := ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ with hτ₁
  set τ₂ : RationalShadowApproximation K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ with hτ₂
  have wed_100 := hσ.1
  have hs : RationalShadowApproximation.SiegelGeneratorStep P A C σ τ₁ τ₂ :=
    HeightOneDivisors.siegel_step_restrict_index P A C σ wed_100 q τ₂ rfl le_rfl le_rfl le_rfl le_rfl
  have hnc := hσ.2.2.2 τ₁ τ₂
  have hm : ∀ f : RationalShadowApproximation K → ℝ, RationalShadowApproximation.mul_volume_ball_le_lintegral_of_circle_average σ τ₁ τ₂ f = f τ₁ := fun f =>
    projection_coloring_apply σ τ₁ τ₂ f rfl wed_100.2.1 rfl
  by_contra hle
  push Not at hle
  refine hnc ⟨hs, by rw [hm, hm]; exact hle, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩

end Corollaries_1.SumProduct_1.HeightOnePrimes_3
