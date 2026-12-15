import P.DifferentiablePointGermMul_M79214

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} {n : ℕ} {U : BoundaryClosedFlags X n} {F G : X → ℝ≥0∞}

theorem paired_integrals_congr (h : EqOn F G U.Ω) : U.paired_integrals_eq_diagonal F = U.paired_integrals_eq_diagonal G :=
  lintegral_congr fun _ => tsum_congr fun x => h x.2.1

theorem integral_eq_of_eq_off_exceptional_set {N : Set X} (hN : volume (U.p '' N) = 0) (h : EqOn F G (U.Ω \ N)) :
    U.paired_integrals_eq_diagonal F = U.paired_integrals_eq_diagonal G := by
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  exact tsum_congr fun x => h ⟨x.2.1, fun hx => hξ ⟨x, hx, x.2.2⟩⟩

theorem lintegral_eq_section_lintegral {S : Set (Space_1 n)} {σ : Space_1 n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (hF : ∀ x ∈ U.Ω, x ∉ σ '' S → F x = 0) :
    U.paired_integrals_eq_diagonal F = ∫⁻ ξ in S, F (σ ξ) := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ, tsum_eq_single (⟨σ ξ, hσ ξ hξ⟩ : U.exists_nearby_value_with_bounded_finset ξ)]
    rintro ⟨x, hx, hp⟩ eva_108
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact eva_108 rfl
  · rw [indicator_of_notMem hξ]
    refine ENNReal.tsum_eq_zero.2 ?_
    rintro ⟨x, hx, hp⟩
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact hξ hζ

theorem lintegral_section_le {S : Set (Space_1 n)} {σ : Space_1 n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (F : X → ℝ≥0∞) : ∫⁻ ξ in S, F (σ ξ) ≤ U.paired_integrals_eq_diagonal F := by
  rw [← lintegral_indicator hS]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ]
    exact ENNReal.le_tsum (f := fun x : U.exists_nearby_value_with_bounded_finset ξ => F x) ⟨σ ξ, hσ ξ hξ⟩
  · simp [indicator_of_notMem hξ]

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
