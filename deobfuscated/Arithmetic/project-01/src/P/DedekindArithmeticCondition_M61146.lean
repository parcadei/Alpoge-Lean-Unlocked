module
public import P.HomogeneousBinaryMap_M53531

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def dedekind_arithmetic_condition_9 : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousBinaryMap F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), pair_family_condition x → (∀ i, f.projective_iterates_proportional (x i)) →
      pair_family_height_1 x ≤ C * ((δ ^ j : ℕ) : ℝ) * j * f.size

end w_arith.uniform_boundedness_of_preperiodic_points
