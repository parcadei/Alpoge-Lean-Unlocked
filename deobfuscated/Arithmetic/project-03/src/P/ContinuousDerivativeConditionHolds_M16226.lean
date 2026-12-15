module

public import P.ComplexLatticeVector_M94780

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g : ℕ}

private theorem matrix_function_regularity_const (a : ℂ) :
    matrix_function_regularity (fun _ : Matrix (Fin g) (Fin g) ℂ => a) :=
  fun _ _ _ => differentiableAt_const a

private theorem matrix_function_regularity_add {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : matrix_function_regularity F) (hG : matrix_function_regularity G) :
    matrix_function_regularity (fun τ => F τ + G τ) :=
  fun τ hτ D => (hF τ hτ D).add (hG τ hτ D)

private theorem matrix_function_regularity_mul {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : matrix_function_regularity F) (hG : matrix_function_regularity G) :
    matrix_function_regularity (fun τ => F τ * G τ) :=
  fun τ hτ D => (hF τ hτ D).mul (hG τ hτ D)

public theorem continuous_derivative_condition_holds : complex_lattice_continuous_derivative_condition := by
  intro g σ F hF P
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨matrix_function_regularity_const _, continuousOn_const⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨matrix_function_regularity_add hp.1 hq.1, hp.2.add hq.2⟩
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact ⟨matrix_function_regularity_mul hp.1 (hF s).1, hp.2.mul (hF s).2⟩

end w_arith.AbelianHeights_1
