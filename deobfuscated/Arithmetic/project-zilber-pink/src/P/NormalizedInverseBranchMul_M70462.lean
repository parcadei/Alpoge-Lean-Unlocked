import P.ExistsPositiveTraceRatio_M89270

set_option autoImplicit false
namespace PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data
variable [Sc] {S : BoundedCoefficientFamily} {i n : ℕ} {a : ℝ}
instance normalized_inverse_branch_mul {b : ℕ → ℝ} [has_normalized_inverse_data S (ModularBranchData b fun X => X * n) i] : has_normalized_inverse_data S (ModularBranchData b (HMul.hMul n)) i := branch_normalized_inverse (v := fun X => X * n) fun X => (mul_comm n X).le
instance normalized_inverse_branch_add {b : ℕ → ℝ} [has_normalized_inverse_data S (ModularBranchData b fun X => X + n) i] : has_normalized_inverse_data S (ModularBranchData b (HAdd.hAdd n)) i := branch_normalized_inverse (v := fun X => X + n) fun X => (add_comm n X).le
instance normalized_inverse_polynomial_mul {b : ℝ → ℝ} [has_normalized_inverse_data S (is_polynomial_map b fun X => X * a) i] : has_normalized_inverse_data S (is_polynomial_map b (HMul.hMul a)) i := normalized_inverse_congr (g := fun X => X * a) fun X => mul_comm a X
instance normalized_inverse_polynomial_add {b : ℝ → ℝ} [has_normalized_inverse_data S (is_polynomial_map b fun X => X + a) i] : has_normalized_inverse_data S (is_polynomial_map b (HAdd.hAdd a)) i := normalized_inverse_congr (g := fun X => X + a) fun X => add_comm a X
end PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data
