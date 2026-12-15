module
public import P.KroneckerReductionHypotheses_M40439

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem period_pair_endomorphism_of_lattice_preserving {W : WeierstrassCurve ℂ}
    (hW : ∀ L : PeriodPair, is_period_pair W L → ∀ α : ℂ,
      (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n)
    (Λ : PeriodPair) (hΛ : is_period_pair W Λ) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (α : ℂ)
    (hα : ∀ ω ∈ (period_pair_of_tau τ).lattice, α * ω ∈ (period_pair_of_tau τ).lattice) : ∃ n : ℤ, α = n := by
  have h2 : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have ht : (τ : ℂ) * Λ.ω₂ = Λ.ω₁ := by rw [hτ, div_mul_cancel₀ _ h2]
  refine hW Λ hΛ α fun ω hω => ?_
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hω
  have hmem : (n : ℂ) + m * (τ : ℂ) ∈ (period_pair_of_tau τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨n, m, by simp [period_pair_of_tau]⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.1 (hα _ hmem)
  simp only [period_pair_of_tau, mul_one] at hab
  exact PeriodPair.mem_lattice.2 ⟨b, a, by linear_combination Λ.ω₂ * hab + (α * m - b) * ht⟩

end Corollaries_1
