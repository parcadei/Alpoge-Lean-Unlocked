import P.PrimitiveRecursionCondition_M79687
import P.VanishingOfOppositeLinearForms_M23309
import P.PrimitiveElementConstant_M44652
import P.ConstantSizeC_M35199
import P.Bounded_M85888

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith.translated_modular_norm

def effective_function_condition : Prop :=
  primitive_recursion_condition_2 → primitive_recursion_condition_1 → ∀ (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ), Computable matrix_coordinate_polynomial_of_nondegenerate → Computable kf →
    Computable₂ fun d t => pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t))

def computable_predicate_condition : Prop :=
  primitive_recursion_condition_2 → primitive_recursion_condition_1 → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => theta_conjugation_inverse_matrix cF d t (J d t) (Q d t)

def computability_condition_2 : Prop := primitive_recursion_condition_2 → primitive_recursion_condition_1 → Computable blockSize_1

def computability_condition_13 : Prop := primitive_recursion_condition_2 → primitive_recursion_condition_1 → Computable ConstantTuple_1.constantSizeC_1

def effective_enumeration_condition : Prop := primitive_recursion_condition_2 → primitive_recursion_condition_1 → Computable₂ w_arith.F.ideal_complexity_bound

end w_arith.E.MultiplicativeMajorantFamily
