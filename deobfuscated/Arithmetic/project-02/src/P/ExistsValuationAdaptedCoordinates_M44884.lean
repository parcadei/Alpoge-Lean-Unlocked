import P.ModelLiftingPrinciples_M50874

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.dyadic_derivation_condition

namespace w_arith.is_rational_affine_slice.BivariateSpecialization

scoped instance (priority := high) h_arg_832 : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

def rational_parameter_function : RatFunc ℚ := RatFunc.X ^ 6 - 1

theorem rational_constant_ne_zero : rational_parameter_function ≠ 0 := by
  intro h
  apply RatFunc.transcendental_X (K := ℚ)
  refine ⟨Polynomial.X ^ 6 - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1, ?_⟩
  simpa [rational_parameter_function] using h

def exists_branched_fibers_and_pullback : ProjectiveImageCriterion ℚ (RatFunc ℚ) where
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  integral_comparison_eq := by
    exact top_unique ((RatFunc.adjoin_X (K := ℚ)).symm.le.trans
      (IntermediateField.adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨1, rfl⟩))))

def rational_bivariate_polynomial : MvPolynomial (Fin 2) ℚ := X 1 ^ 6 - X 0 ^ 6

theorem aeval_branched_fiber_polynomial : aeval exists_branched_fibers_and_pullback.x rational_bivariate_polynomial = rational_parameter_function := by
  show aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X 1 ^ 6 - X 0 ^ 6) = RatFunc.X ^ 6 - 1
  simp

def branched_equations : GradedEquationFamily exists_branched_fibers_and_pullback where
  count := 1
  size := 1
  eqn _ _ := rational_bivariate_polynomial
  deg _ := 6
  level := 2
  weight _ := 1
  trace_constant_pos := two_pos
  homogeneous _ _ := (isHomogeneous_X_pow 1 6).sub (isHomogeneous_X_pow 0 6)
  proper _ := ⟨0, by rw [aeval_branched_fiber_polynomial]; exact rational_constant_ne_zero⟩

def exists_valuation_adapted_coordinates : Fin 1 → RatFunc ℚ := fun _ => RatFunc.X

def coeff (i : Fin 2) : RatFunc ℚ := RatFunc.X ^ (i : ℕ) / rational_parameter_function

end w_arith.is_rational_affine_slice.BivariateSpecialization
