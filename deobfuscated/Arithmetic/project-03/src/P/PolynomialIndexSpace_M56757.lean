module
public import P.NumberFieldPolynomialBound_M81247

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.DifferentialMatrixModel
open Polynomial NumberField Height Module

abbrev coordinate_index (M : ℕ) := MvPolynomial (Fin M) ℚ

abbrev polynomial_index_space_1 (M n : ℕ) := MvPolynomial (Fin n) (coordinate_index M)

abbrev polynomial_level_space (M n : ℕ) := MvPolynomial (Fin n) (polynomial_index_space_1 M n)

def generic_bounded_poly (M : ℕ) : (coordinate_index M)[X] := X ^ M + ∑ i : Fin M, C (MvPolynomial.X i) * X ^ (i : ℕ)

def polynomial_of_coefficients {F : Type} [Field F] {M : ℕ} (b : Fin M → F) : F[X] := X ^ M + ∑ i : Fin M, C (b i) * X ^ (i : ℕ)

def generic_poly_derivative_resultant (M : ℕ) : coordinate_index M := resultant (generic_bounded_poly M) (derivative (generic_bounded_poly M))

def coordinate_ring_condition {M n : ℕ} (i : Fin n) : polynomial_level_space M n := MvPolynomial.C (MvPolynomial.X i)

def integral_coordinate_polynomial {M n : ℕ} (i : Fin n) : polynomial_level_space M n := MvPolynomial.X i

def auxiliary_relation_ideal (M n N : ℕ) : Ideal (polynomial_level_space M n) :=
  Ideal.span (Set.range fun i : Fin n =>
    integral_coordinate_polynomial i ^ N - ((generic_bounded_poly M).map (algebraMap (coordinate_index M) (polynomial_level_space M n))).eval (coordinate_ring_condition i))

section Eval
variable {F : Type} [Field F] [CharZero F] {M n : ℕ}

def coordinate_eval_hom_1 (b : Fin M → F) : coordinate_index M →+* F := MvPolynomial.eval₂Hom (algebraMap ℚ F) b

def eval_right_variables (b : Fin M → F) (t : Fin n → F) : polynomial_index_space_1 M n →+* F := MvPolynomial.eval₂Hom (coordinate_eval_hom_1 b) t

def parameter_evaluation_1 (b : Fin M → F) (t y : Fin n → F) : polynomial_level_space M n →+* F := MvPolynomial.eval₂Hom (eval_right_variables b t) y

end Eval

def parameter_height_condition {F : Type} [Field F] [NumberField F] {M n : ℕ} (N : ℕ) (C₁ ε C : ℝ) (b : Fin M → F)
    (t y : Fin n → F) : Prop :=
  finsum_over_fiber_eq_base_add_ite N M * ∑ i, point_height (polynomial_of_coefficients b) (t i) ≤
    C₁ * (∑ j, logHeight₁ (b j) + n * finrank ℚ F) +
      ε * (∑ j, logHeight₁ (b j) + ∑ i, logHeight₁ (t i) + ∑ i, logHeight₁ (y i)) +
        C * (1 + Real.log |(discr F : ℝ)|)

end w_arith.quadratic_field_conjugate_height_bound.Frame.DifferentialMatrixModel
