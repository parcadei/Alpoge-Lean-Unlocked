import Mathlib
set_option autoImplicit false

namespace ValuedPolynomial_5
open MvPolynomial

structure ProjectiveEndomorphismData (K : Type) [Field K] (N δ : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K
  hom : ∀ i, (F i).IsHomogeneous δ
  eq_zero_of_residue_pairings : ∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N δ : ℕ}
noncomputable def ProjectiveEndomorphismData.arithmeticAction_1 (f : ProjectiveEndomorphismData K N δ) (x : Fin (N + 1) → K) : Fin (N + 1) → K := fun i => eval x (f.F i)
def ProjectiveEndomorphismData.FermionicVacuumRelations (f : ProjectiveEndomorphismData K N δ) (x : Fin (N + 1) → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.arithmeticAction_1^[n] x = c • f.arithmeticAction_1^[m] x
noncomputable def ProjectiveEndomorphismData.iff_exists_bounded_block_data [NumberField K] (f : ProjectiveEndomorphismData K N δ) (x : Fin (N + 1) → K) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => Height.logHeight (f.arithmeticAction_1^[n] x) / (δ : ℝ) ^ n

def erdos_szemeredi_conjecture : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → (c * Module.finrank ℚ K ^ κ : ℕ) * f.iff_exists_bounded_block_data x ≤ 1 → eval x G = 0
def erdos_szemeredi_condition_2 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.FermionicVacuumRelations x → eval x G = 0

end ValuedPolynomial_5
