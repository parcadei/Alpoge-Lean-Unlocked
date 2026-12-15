module

public import P.PairedIntegralsEqDiagonal_M45704
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def dirichlet_term (sh : G → ℕ → ℝ) (σ : G) (s : ℂ) (pj : ℕ × ℕ) : ℂ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    (Real.log pj.1 * ∑ c with c ^ pj.2 = σ, sh c pj.1 : ℝ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s))
  else 0

structure FiniteComplexExpansion (sh : G → ℕ → ℝ) where
  idx : Type
  [fin : Fintype idx]
  fn : idx → ℂ → ℂ
  coef : G → idx → ℂ
  C : ℝ
  B : ℝ
  exists_polynomial_of_growth : ∀ k, Differentiable ℂ (fn k)
  differential_condition_on : ∀ k s, 1 / 2 < s.re → fn k s ≠ 0
  finrank_span_aeval_le : ∀ k s, 0 ≤ s.re → ‖fn k s‖ ≤ C * (1 + ‖s‖) ^ B
  lower : ∀ k (t : ℝ), 1 / C ≤ ‖fn k (2 + t * I)‖
  ring_eq : ∀ σ k, coef σ⁻¹ k = starRingEnd ℂ (coef σ k)
  specializes_to_endomorphism_polynomial : ∀ σ s, 1 < s.re → HasSum (dirichlet_term sh σ s)
    (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, coef σ k * (deriv (fn k) s / fn k s))

attribute [instance] FiniteComplexExpansion.fin

noncomputable def FiniteComplexExpansion.exists_aeval_compatible_specialization {sh : G → ℕ → ℝ} (D : FiniteComplexExpansion sh) (γ : ℝ) (σ : G) : ℂ :=
  ∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) (1 / 2 + γ * I) : ℂ)

end ExtendedRiemannHypothesis_1
