module
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame
open Polynomial NumberField Height

section Defs
variable {F : Type} [Field F]

def polynomial_point_pairs (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.1 ^ N = f.eval p.2}

def bounded_polynomial_values (N : ℕ) (f : F[X]) : Set F := {t | f.eval t ≠ 0 ∧ ∃ y : F, y ^ N = f.eval t}

def taylor_neg_next_coeff_div_nat_degree (g : F[X]) : F[X] := taylor (-(g.nextCoeff / (g.natDegree : F))) g

def interior_coefficients (g : F[X]) : Fin (g.natDegree - 1) → F :=
  fun i => (taylor_neg_next_coeff_div_nat_degree g).coeff (g.natDegree - (i + 2)) ^ (g.natDegree.factorial / (i + 2))

def number_field_polynomial_height [NumberField F] (g : F[X]) : ℝ := logHeight (interior_coefficients g) / (g.natDegree.factorial : ℝ)

def translate_polynomial (f : F[X]) (t : F) : F[X] := C (f.eval t)⁻¹ * (taylor t f).reverse

def point_height [NumberField F] (f : F[X]) (t : F) : ℝ := number_field_polynomial_height (translate_polynomial f t)

def translated_polynomial_coeff (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i] f).eval t
  else if i = f.natDegree then t
  else if i = f.natDegree + 1 then t + 1
  else if i = f.natDegree + 2 then 1 + 1 / t
  else 1 + y

def translated_polynomial_coefficient (N : ℕ) (f : F[X]) (t y : F) (i : ℕ) : F :=
  if i < f.natDegree then (derivative^[i + 1] f).eval t / (derivative^[i] f).eval t
  else if i = f.natDegree then 1 / t
  else if i = f.natDegree + 1 then 1 / (t + 1)
  else if i = f.natDegree + 2 then -1 / (t * (t + 1))
  else (derivative f).eval t / ((N : F) * y ^ (N - 1) * (1 + y))

def matrix_transform_polynomial (M : ℕ) (γ : Matrix (Fin 2) (Fin 2) F) (f : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (M + 1), C (f.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (M - i)

end Defs

def PointTransferHypotheses {F : Type} [Field F] [NumberField F] (N : ℕ) (f : F[X]) (w : FinitePlace F) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

def finsum_over_fiber_eq_base_add_ite (N M : ℕ) : ℝ := 1 - (M : ℝ) / ((N : ℝ) * ((M : ℝ) - 2))

def derivation_valuation_condition (𝒟 : Set ℕ) : Prop := w_arith.V.admissible_error_bound 𝒟 fun C L => C * (1 + L)

end w_arith.quadratic_field_conjugate_height_bound.Frame
