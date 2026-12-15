import P.ArithmeticAction_M38740
set_option autoImplicit false

namespace HomogeneousFieldForms

def projective_point_field_condition : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.iff_exists_bounded_block_data x.rep ≤ 1}.encard ≤ B

end HomogeneousFieldForms
