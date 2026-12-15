import P.ArithmeticAction_M38740
set_option autoImplicit false

namespace ValuedFieldExtensions_3

def Uniform_1 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | f.FermionicVacuumRelations x.rep}.encard ≤ B

end ValuedFieldExtensions_3
