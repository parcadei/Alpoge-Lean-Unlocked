module

public import P.PrimePairShift_M10277
public import P.ExistsAevalCompatibleSpecialization_M98670
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def log_deriv_kernel (ξ h x : ℝ) : ℝ :=
  max 0 (min 1 ((ξ + h - x) / h))

noncomputable def complex_kernel_3 (ξ h : ℝ) (s : ℂ) : ℂ :=
  (((ξ + h : ℝ) : ℂ) ^ (s + 1) - ((ξ : ℝ) : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

noncomputable def FiniteComplexExpansion.evaluate_complex_expansion (D : FiniteComplexExpansion sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, D.coef σ k * logDeriv (D.fn k) s) *
    complex_kernel_3 ξ h s

end ExtendedRiemannHypothesis_1
