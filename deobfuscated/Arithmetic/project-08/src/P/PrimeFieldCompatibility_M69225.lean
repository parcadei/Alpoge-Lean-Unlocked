module
public import P.FinsumOverFiberEqBaseAddIte_M73202

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1
open Polynomial w_arith.quadratic_field_conjugate_height_bound.Frame

variable {F : Type} [Field F]

def polynomial_local_value (f : F[X]) (t : F) : F := resultant (translate_polynomial f t) (derivative (translate_polynomial f t))

def polynomial_absolute_size_2 (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ := ⨆ i, w (interior_coefficients g i)

def polynomial_size_bound_11 (N M : ℕ) : ℝ := 1 / ((N : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2))

def local_polynomial_term_size (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) (t y : F) (i : ℕ) : ℝ :=
  Real.log (w (translated_polynomial_coefficient N f t y i)) - polynomial_size_bound_11 N f.natDegree * Real.log (w (polynomial_local_value f t)) -
    finsum_over_fiber_eq_base_add_ite N f.natDegree / (f.natDegree.factorial : ℝ) * Real.log (polynomial_absolute_size_2 w (translate_polynomial f t))

def prime_field_compatibility (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

end w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1
