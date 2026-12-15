import P.ModelLiftingPrinciples_M84814
import P.NumberFieldDegreeHypothesisHolds_M18111

namespace w_arith.SzpiroConjectureSharp_2
open Corollaries_1

def degree_dimension_bound_1 (d n : ℕ) : ℕ := 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)

theorem szpiro_field_sharp_const_eq_explicit : szpiroFieldSharpConst_1 degree_dimension_bound_1 =
    fun d m => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 := by
  funext d m
  rw [szpiroFieldSharpConst_1, degree_dimension_bound_1, szpiroIndex_1, add_assoc (36 * m)]

theorem szpiro_degree_bound_eq_explicit : szpiro_degree_bound_at_index degree_dimension_bound_1 =
    fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  funext d m
  rw [szpiro_degree_bound_at_index, degree_dimension_bound_1, szpiro_index_bound, add_assoc (3 * m)]

theorem sharp_abc_reciprocal_bound (d t : ℕ) : AbcStatement_1.SharpInequalityAt_1 d (1 / ((t : ℝ) + 1)) (degree_dimension_bound_1 d t) := by
  rw [degree_dimension_bound_1]
  exact FixedDegree_1.sharp_fixed_degree_inequality d t

theorem OverField_1 : ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    SzpiroFieldSharpWith_1 C ∧ JInvariantHeightFieldSharpWith_1 C ∧ GeneralisedSzpiroFieldSharpWith_1 C := fun C hC => by
  rw [hC, ← szpiro_field_sharp_const_eq_explicit]
  exact ⟨(number_field_integrality_holds_1 _ sharp_abc_reciprocal_bound).1, (number_field_integrality_holds_1 _ sharp_abc_reciprocal_bound).2,
    (dedekind_extension_condition_holds_8 _ sharp_abc_reciprocal_bound).1⟩

theorem explicit_double_exponential_bound :
    binary_szpiro_constant_bound fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  rw [← szpiro_degree_bound_eq_explicit]
  exact (dedekind_extension_condition_holds_8 _ sharp_abc_reciprocal_bound).2

end w_arith.SzpiroConjectureSharp_2
