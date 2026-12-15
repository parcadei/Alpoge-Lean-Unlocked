import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
namespace PolynomialMethods.polynomial_differential_condition_11
def norm_sq_mul_pow_le_sum_of_squares {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def Int_100 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
variable {R j a c c' : ℕ} {f g : ℝ → ℝ}
theorem Int_100.mono (h : Int_100 c f) (l : c ≤ c') : Int_100 c' f := fun x p => (h x p).trans (pow_le_pow_right₀ (by linarith) l)
variable (B : ContainsSpecialLinear_1 R)
include B
theorem exists_finite_exceptional_valuation_set : Int_100 (A j R) fun x => x := Int_100.mono (c := 1) (fun x p => by rw [abs_of_nonneg p]; linarith) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
theorem exists_factorial_unit_bound (h : a ≤ A j R) : Int_100 (A j R) fun _ => a := Int_100.mono (fun x p => (Nat.abs_cast a).trans_le
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))) h
theorem analytic_composition_bound : Int_100 (A j R) fun _ => 1 := by simpa using exists_factorial_unit_bound B (a := 1) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
theorem ana_101 : Int_100 (A j R) fun _ => 2 := exists_factorial_unit_bound B (a := 2) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
theorem theta_polynomial_criterion (p : Int_100 (A j R) f) (q : Int_100 (A j R) g) : Int_100 (A (j + 1) R) fun x => f x + g x := Int_100.mono (c := A j R + 1) (fun x h =>
  (abs_add_le _ _).trans (by rw [pow_succ]; nlinarith [p x h, q x h, mul_nonneg h ((abs_nonneg _).trans (p x h))]))
  (NumberFieldPolynomials_5.ad B le_rfl (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)))
theorem pm (p : Int_100 (A j R) f) (q : Int_100 (A j R) g) : Int_100 (A (j + 1) R) fun x => f x * g x := Int_100.mono (fun x h => by
  rw [abs_mul, pow_add]; exact mul_le_mul (p x h) (q x h) (abs_nonneg _) ((abs_nonneg _).trans (p x h))) (NumberFieldPolynomials_5.ad B le_rfl le_rfl)
theorem exists_uniform_valuation_bound_of_is_algebraic (p : Int_100 (A j R) f) (h : a ≤ A j R) : Int_100 (A (j + 1) R) fun x => f x ^ a := Int_100.mono (fun x q => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (p x q) a) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B le_rfl h)
end PolynomialMethods.polynomial_differential_condition_11
