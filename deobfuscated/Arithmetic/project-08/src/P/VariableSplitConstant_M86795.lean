module
public import P.SplitPolynomialVariables_M12160

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
open MvPolynomial

namespace univariate_specialization_condition_2

variable {ι : Type} [DecidableEq ι]

theorem variable_split_constant (T : Finset ι) (a : ℤ) : split_polynomial_variables_1 T (C a) = C (C a) := by
  simp [split_polynomial_variables_1]

theorem variable_split_add (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    split_polynomial_variables_1 T (p + q) = split_polynomial_variables_1 T p + split_polynomial_variables_1 T q := by
  simp [split_polynomial_variables_1]

theorem variable_split_mul (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    split_polynomial_variables_1 T (p * q) = split_polynomial_variables_1 T p * split_polynomial_variables_1 T q := by
  simp [split_polynomial_variables_1]

end univariate_specialization_condition_2

open univariate_specialization_condition_2 in
theorem univariate_specialization_condition_1 : univariate_specialization_condition_2 := by
  intro ι _ T ρ h W
  induction W using MvPolynomial.induction_on with
  | C a => rw [variable_split_constant]; simp
  | add p q hp hq => simp only [variable_split_add, map_add, hp, hq]
  | mul_X p n hp =>
    rw [variable_split_mul, map_mul, map_mul, hp, map_mul]
    congr 1
    rcases n with _ | i
    · simp [split_polynomial_variables_1, split_variable_index]
    · by_cases hi : i ∈ T
      · simp [split_polynomial_variables_1, split_variable_index, hi]
      · simp [split_polynomial_variables_1, split_variable_index, hi]

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
