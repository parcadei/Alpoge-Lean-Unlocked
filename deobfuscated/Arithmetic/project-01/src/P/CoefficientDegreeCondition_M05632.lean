import P.Core_M98206
import P.ChainOfInjectiveReindexing_M50399
import P.FieldRangeLeOfRatiosGenerate_M71913

namespace is_dependent_over_set

open Matrix MvPolynomial ComplexArithmetic.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def coefficient_degree_condition (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end is_dependent_over_set
