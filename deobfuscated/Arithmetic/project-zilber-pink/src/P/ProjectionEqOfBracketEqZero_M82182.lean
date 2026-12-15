import P.ExistsUniformValuationBoundOfIsAlgebra_M40802

set_option autoImplicit false
namespace PolynomialMethods.polynomial_differential_condition_11
variable {R j k : ℕ} {f : ℝ → ℝ} {P : ℕ → Prop}
theorem affine_lie_morphism_of_torsion_fixed (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ p => ⟨NumberFieldPolynomials_5.up p.1 e, p.2⟩
theorem image_kernel_factorizations (h : ∃ c ≤ A j (A k R), P c) : ∃ c ≤ A (j + k) R, P c := NumberFieldPolynomials_5.iterate_bound_add ▸ h
variable (B : ContainsSpecialLinear_1 R)
include B
theorem projection_eq_of_bracket_eq_zero : Int_100 (A j R) fun _ => 3 := exists_factorial_unit_bound B (a := 3) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide))
theorem thi_100 {a : ℝ} (h : |a| ≤ R) : Int_100 (A j R) fun _ => |a| := fun x p =>
  ((abs_abs a).trans_le h).trans ((le_abs_self _).trans (exists_factorial_unit_bound B (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) x p))
theorem exists_bounded_power_majorant (h : Int_100 (A j R) f) : ∃ a ≤ A (j + 1) R, ∀ x, 2 ≤ x → f x ≤ x ^ a := ⟨2 * A j R, NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations B (by decide)) le_rfl,
  fun x p => (le_abs_self _).trans ((h x (by linarith)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _))⟩
end PolynomialMethods.polynomial_differential_condition_11
