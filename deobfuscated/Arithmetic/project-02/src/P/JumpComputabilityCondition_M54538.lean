import P.EffectiveResolutionBounds_M80188
import P.IterateAckLeSucc_M12325

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.E w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

def computability_condition_8 : Prop := Num_100 field_computation_bound_1

def jump_computability_condition : Prop := Computable field_computation_bound_1

def effective_coding_condition : Prop := ∀ b, jump_1^[8] (baseBound_1 constantZero_1 blockSize_1) b ≤ field_computation_bound_1 b

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
