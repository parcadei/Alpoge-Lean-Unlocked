import P.ArithmeticAction_M38740
set_option autoImplicit false

namespace ValuedPolynomial_5

def projective_endomorphism_lower_bound : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphismData K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.FermionicVacuumRelations x → 1 ≤ (δ : ℝ) ^ (c * Module.finrank ℚ K ^ κ) * f.iff_exists_bounded_block_data x

end ValuedPolynomial_5
