import P.NormSqMulPowLeSumOfSquares_M43018
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.MatrixReductionOfAuxiliaryBounds_M34357

set_option autoImplicit false
namespace PolynomialMethods.NumberFieldPolynomials_5
open finite_scale_index
variable {D : IsHypersurfacePresentation} {R j k : ℕ} {z : ℂ}
theorem image_kernel_factorizations {P : ℕ → Prop} (h : ∃ c ≤ A j (A k R), P c) {i : ℕ} (e : j + k ≤ i := by decide) : ∃ c ≤ A i R, P c :=
  h.imp fun _ h => ⟨up (h.1.trans_eq iterate_bound_add) e, h.2⟩
theorem affine_lie_morphism_of_torsion_fixed {P : ℕ → Prop} (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨up h.1 e, h.2⟩
theorem analytic_at_of_local_condition {P : ℕ → Prop} (h : ∃ c ≤ R, P c) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨polynomial_sum_range_bound h.1, h.2⟩
theorem exists_uniform_power_bound_1 {R' : ℕ} (h : is_dependent_over_set R z) (e : R ≤ R') : is_dependent_over_set R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans e, fun i => (h.2.2.1 i).trans (by exact_mod_cast e), h.2.2.2⟩
theorem abs_det_le_of_expression_bound (B : ContainsSpecialLinear_1 R) (h : PolynomialExpressionBound D R) : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ A 6 R := (nat_abs_det_le_2 h.2).trans
  (exists_bounded_conjugate_cocharacter B (trace_mul_nilpotent_eq_zero B (polynomial_sum_range_bound h.1)) (exists_uniform_valuation_bound_of_is_algebraic B (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound h.1) (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound h.1) (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound le_rfl) (polynomial_sum_range_bound le_rfl)))) (polynomial_sum_range_bound h.1)))
end PolynomialMethods.NumberFieldPolynomials_5
