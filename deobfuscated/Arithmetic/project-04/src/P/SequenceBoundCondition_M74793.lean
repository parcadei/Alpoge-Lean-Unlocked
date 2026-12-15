module
public import P.EffectiveResolutionBounds_M80188

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1

def sequence_bound_condition (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Num_100 G → faltings_coset_bound_1 G → StableLiftFamily (jump_1^[k] G) P

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
