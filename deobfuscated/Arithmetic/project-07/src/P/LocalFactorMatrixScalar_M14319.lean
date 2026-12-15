module
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem local_factor_matrix_scalar {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (period_pair_of_tau τ).lattice, α * ω ∈ (period_pair_of_tau τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : PrescribedLocalFactors X τ τ) : ∃ n : ℤ, X = n • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨-, hc⟩ := hX
  set α : ℂ := (X 1 0 : ℂ) * τ + X 1 1 with hα
  have h_mem_1612 : α ∈ (period_pair_of_tau τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 1 1, X 1 0, by simp [period_pair_of_tau, hα]; ring⟩
  have h_mem_378 : α * (τ : ℂ) ∈ (period_pair_of_tau τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 0 1, X 0 0, by simp [period_pair_of_tau, ← hc]; ring⟩
  obtain ⟨n, hn⟩ := hτ α fun ω hω => by
    obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hω
    have e : α * ((a : ℂ) * (period_pair_of_tau τ).ω₁ + b * (period_pair_of_tau τ).ω₂) =
        a • α + b • (α * (τ : ℂ)) := by simp [period_pair_of_tau]; ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ h_mem_1612) (Submodule.smul_mem _ _ h_mem_378)
  have hlo_156 : X 1 0 = 0 := by
    have := congrArg Complex.im hn
    simp [hα] at this
    exact this.resolve_right τ.im_pos.ne'
  have h_loc_5274 : X 1 1 = n := by
    have := congrArg Complex.re hn
    simp [hα, hlo_156] at this
    exact_mod_cast this
  rw [hn] at hc
  have h_loc_19828 : X 0 0 = n := by
    have := congrArg Complex.im hc
    simp at this
    exact this.resolve_right τ.im_pos.ne'
  have hei_103 : X 0 1 = 0 := by
    have := congrArg Complex.re hc
    simp [h_loc_19828] at this
    exact_mod_cast this
  refine ⟨n, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_loc_19828, hei_103, hlo_156, h_loc_5274]

end Corollaries_1
