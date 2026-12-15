import P.HeightBoundOfCoreSize_M09117
import P.HeightMarginInequality_M78036
import P.SharpAbcAtReciprocal_M66698
import P.ZeroFamilyAdmissible_M37779

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open w_arith.E.ValuationOperatorBounds

def height_growth_function (local_log_height : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ := ((kernel_vector_bound core_size_bound ∘ genus_degree_bound_1) ∘ size) ∘ local_height_majorant local_log_height

def global_height_majorant (B : ℕ → ℕ) (local_log_height : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  comparison_size_bound (local_height_majorant local_log_height) (comparison_size_bound size (comparison_size_bound genus_degree_bound_1
    fun g m => (B (kernel_vector_bound_1 core_size_bound g m) + 1) * kernel_vector_bound_1 core_size_bound g m))

def local_height_majorant_1 (B : ℕ → ℕ) (local_log_height : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  arithmetic_comparison_bound (height_growth_function local_log_height size) (global_height_majorant B local_log_height size)

variable {B : ℕ → ℕ} {local_log_height : ℕ → ℕ → ℕ} {size : ℕ → ℕ}

theorem height_size_condition (hB : polynomial_bound_condition B) (hA : local_height_size_condition local_log_height size) :
    effective_height_condition_1 (height_growth_function local_log_height size) (global_height_majorant B local_log_height size) :=
  finite_size_composition_criterion hB height_bound_of_core_size dedekind_core_size_bound hA (local_log_height_integral_condition w_arith.exists_symplectic_action_with_shift.witt_auxiliary_polynomial_of_char_p local_log_height)

theorem sharp_inequality_at_inv_succ (hB : polynomial_bound_condition B) (hA : local_height_size_condition local_log_height size) (d n : ℕ) :
    AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (local_height_majorant_1 B local_log_height size d n) :=
  sharp_abc_at_reciprocal (height_size_condition hB hA) d n

theorem computable_local_height_bound (hA : local_height_size_condition local_log_height size) (d n : ℕ) :
    AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (local_height_majorant_1 w_arith.E.constantZero_1 local_log_height size d n) :=
  sharp_inequality_at_inv_succ w_arith.zero_family_admissible hA d n

end w_arith.exists_symplectic_action_with_shift.four_term_bounds
