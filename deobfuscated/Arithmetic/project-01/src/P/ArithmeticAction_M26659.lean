import Mathlib
set_option autoImplicit false

namespace AlgebraicCoordinates_1
open MvPolynomial

structure ProjectiveEndomorphismData (K : Type) [Field K] (δ : ℕ) where
  F : Fin 3 → MvPolynomial (Fin 3) K
  hom : ∀ i, (F i).IsHomogeneous δ
  eq_zero_of_residue_pairings : ∀ x : Fin 3 → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {δ : ℕ}
noncomputable def ProjectiveEndomorphismData.arithmeticAction_1 (f : ProjectiveEndomorphismData K δ) (x : Fin 3 → K) : Fin 3 → K := fun i => eval x (f.F i)
def ProjectiveEndomorphismData.FermionicVacuumRelations (f : ProjectiveEndomorphismData K δ) (x : Fin 3 → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.arithmeticAction_1^[n] x = c • f.arithmeticAction_1^[m] x
def ProjectiveEndomorphismData.EquivariantAnalyticProjection (f : ProjectiveEndomorphismData K δ) (x : Fin 3 → K) : Prop := ∃ (n : ℕ) (c : K), 0 < n ∧ f.arithmeticAction_1^[n] x = c • x

def FiberDegreeBounds : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K δ),
  ∃ (G : MvPolynomial (Fin 3) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.FermionicVacuumRelations x → eval x G = 0
def sum_product_growth_condition : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.EquivariantAnalyticProjection P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ
def erdos_szemeredi_conjecture_1 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.FermionicVacuumRelations P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ

end AlgebraicCoordinates_1
