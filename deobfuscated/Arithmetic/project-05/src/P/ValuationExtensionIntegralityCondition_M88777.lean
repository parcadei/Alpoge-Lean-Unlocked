module
public import P.ExistsPosOfLocalEvalBounds_M24238

@[expose] public section

open Polynomial

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1

def valuation_extension_integrality_condition : Prop :=
  ∀ f g k : ℤ[X], f = g * k → f ≠ 0 → integer_polynomial_size g ≤ growth_index_bound f.natDegree (integer_polynomial_size f)

def polynomial_specialization_condition_118 : Prop :=
  ∀ f : ℤ[X], f ≠ 0 → 1 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure

def polynomial_family_condition_35 : Prop :=
  ∀ (f g : ℤ[X]) (m n h : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → integer_polynomial_size f ≤ h → integer_polynomial_size g ≤ h →
    (f.resultant g m n).natAbs ≤ factorial_mul_height_pow_sum m n h

def multivariate_polynomial_condition_42 : Prop :=
  ∀ (n D : ℕ) (f : MvPolynomial (Fin n) ℤ), (∀ i, f.degreeOf i ≤ D) →
    integer_polynomial_size (exists_pos_of_local_eval_bounds n D f) = integer_polynomial_size_3 f ∧ (exists_pos_of_local_eval_bounds n D f).natDegree ≤ (D + 1) ^ n ∧ (exists_pos_of_local_eval_bounds n D f = 0 → f = 0)

def polynomial_reduction_condition_20 : Prop :=
  ∀ (n D : ℕ) (f g k : MvPolynomial (Fin n) ℤ), f = g * k → f ≠ 0 → (∀ i, f.degreeOf i ≤ D) →
    integer_polynomial_size_3 g ≤ growth_index_bound ((D + 1) ^ n) (integer_polynomial_size_3 f)

def computable_pair : Prop :=
  Computable₂ recursive_quadratic_bound ∧ Computable₂ growth_index_bound ∧ Computable fun a : ℕ × ℕ × ℕ => factorial_mul_height_pow_sum a.1 a.2.1 a.2.2

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
