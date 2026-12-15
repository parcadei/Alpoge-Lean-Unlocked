module
public import P.PrimePolynomialRealBound_M01450

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

namespace nat_degree_shift_product

theorem nat_degree_comp_add_const (f : ℤ[X]) (s : ℤ) : (f.comp (X + C s)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem comp_add_const_ne_zero {f : ℤ[X]} (hf : f ≠ 0) (s : ℤ) : f.comp (X + C s) ≠ 0 := by
  intro h
  have hl := leadingCoeff_comp (p := f) (q := X + C s) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hl
  exact hf (leadingCoeff_eq_zero.mp hl.symm)

end nat_degree_shift_product

open nat_degree_shift_product in
theorem nat_degree_shift_product_eq : nat_degree_shift_product := by
  intro f S
  unfold relation_endomorphism
  by_cases hf : f = 0
  · subst hf
    simp only [zero_comp, Finset.prod_const, natDegree_zero, mul_zero]
    exact Nat.le_zero.mp ((natDegree_pow_le).trans (by simp))
  · rw [natDegree_prod _ _ (fun s _ => comp_add_const_ne_zero hf s)]
    simp only [nat_degree_comp_add_const, Finset.sum_const, smul_eq_mul]

end w_arith.FinitePolynomialEstimates
