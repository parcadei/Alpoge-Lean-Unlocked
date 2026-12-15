module
public import P.EffectiveResolutionBounds_M80188

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

def size_bound_1 (b : ℕ) : ℕ := ack (4 * b + 21) (b + 5)

def uniform_growth_bound_1 (A : ℕ → ℕ) : Prop :=
  Num_100 A ∧ StableLiftFamily A EffectiveResolutionBounds ∧ StableLiftFamily A Local_1 ∧ StableLiftFamily A fun G => admissible_degree_predicate G fun _ => True

def indexed_growth_property (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ A : ℕ → ℕ, uniform_growth_bound_1 A → StableLiftFamily (jump_1^[k] A) P

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
