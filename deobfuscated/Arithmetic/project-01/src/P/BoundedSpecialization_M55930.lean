import P.ArithmeticAction_M38740
set_option autoImplicit false

namespace ValuedPolynomialAlgebra

def Uniform_1 : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | f.FermionicVacuumRelations x.rep}.encard ≤ (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def projective_point_field_condition : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | (ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.iff_exists_bounded_block_data x.rep ≤ 1}.encard ≤
    (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def BoundedSpecialization : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ) (x : Fin (N + 1) → K), x ≠ 0 → ¬ f.FermionicVacuumRelations x →
  1 < (ack 7 (N + δ + Module.finrank ℚ K) * δ ^ ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.iff_exists_bounded_block_data x

end ValuedPolynomialAlgebra
