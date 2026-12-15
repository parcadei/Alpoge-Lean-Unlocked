import P.ArithmeticAction_M38740
set_option autoImplicit false

namespace ValuedFieldExtensions_3
open MvPolynomial

def projective_point_field_condition : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.iff_exists_bounded_block_data x.rep ≤ 1}.encard ≤ B
def BoundedSpecialization : Prop := ∀ N δ d, 2 ≤ δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, x ≠ 0 → ¬ f.FermionicVacuumRelations x → ε ≤ f.iff_exists_bounded_block_data x
noncomputable def size {K : Type} [Field K] [NumberField K] {N δ : ℕ} (g : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ) : ℝ :=
  Height.logHeight fun p : Fin (N + 1) × (Fin (N + 1) → Fin (δ + 1)) => (g.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
def Lang_1 : Prop := ∀ N δ d, 1 ≤ N → 2 ≤ δ → ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.arithmeticAction_1^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ), (∀ y, g.arithmeticAction_1 (u.1.mulVec y) = u.1.mulVec (f.arithmeticAction_1 y)) ∧ c * (1 + size g) ≤ f.iff_exists_bounded_block_data x

end ValuedFieldExtensions_3
