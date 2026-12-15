module

public import P.IntegralLieMatrixRealization_M45919

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.TaylorNodes

open Polynomial ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants

variable {k : ℕ} (node : Fin k → ℤ)

def scaled_matrix_product_expansion (m : ℕ) (v : Fin k) (j i : ℕ) : ℤ :=
  (taylor (node v) (X ^ i * auxiliary_int_polynomial node ^ j)).coeff m

def exists_denominator_dual_derivation_basis (s p : ℕ) (v : Fin k) : ℤ :=
  (taylor (node v) (auxiliary_int_polynomial node ^ s)).coeff p

theorem node_poly_factor (v : Fin k) : auxiliary_int_polynomial node = (X - C (node v)) * lagrange_numerator node v := by
  unfold auxiliary_int_polynomial lagrange_numerator
  exact (Finset.mul_prod_erase Finset.univ (fun w => X - C (node w)) (Finset.mem_univ v)).symm

theorem taylor_auxiliary_pow (v : Fin k) (s : ℕ) :
    taylor (node v) (auxiliary_int_polynomial node ^ s) = X ^ s * taylor (node v) (lagrange_numerator node v) ^ s := by
  rw [taylor_pow, node_poly_factor node v, taylor_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    mul_pow]

theorem scaled_expansion_eq_zero {m j : ℕ} (v : Fin k) (i : ℕ) (h : m < j) : scaled_matrix_product_expansion node m v j i = 0 := by
  unfold scaled_matrix_product_expansion
  rw [taylor_mul, taylor_auxiliary_pow, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]

theorem dual_coefficient_eq_zero_of_lt {s p : ℕ} (v : Fin k) (h : p < s) : exists_denominator_dual_derivation_basis node s p v = 0 := by
  unfold exists_denominator_dual_derivation_basis
  rw [taylor_auxiliary_pow, coeff_X_pow_mul', if_neg (by omega)]

theorem diagonal_denominator_eq_prod (v : Fin k) (s : ℕ) :
    exists_denominator_dual_derivation_basis node s s v = (∏ w ∈ Finset.univ.erase v, (node v - node w)) ^ s := by
  unfold exists_denominator_dual_derivation_basis
  rw [taylor_auxiliary_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← taylor_pow,
    taylor_coeff_zero, eval_pow]
  congr 1
  simp [lagrange_numerator, eval_prod]

theorem diagonal_basis_coeff_ne_zero (hinj : Function.Injective node) (v : Fin k) (s : ℕ) :
    exists_denominator_dual_derivation_basis node s s v ≠ 0 := by
  rw [diagonal_denominator_eq_prod]
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_)
  exact (Finset.ne_of_mem_erase hw) (hinj h).symm

theorem matrix_coefficient_convolution (v : Fin k) (m j i s : ℕ) :
    scaled_matrix_product_expansion node m v (j + s) i =
      ∑ p ∈ Finset.range (m + 1), exists_denominator_dual_derivation_basis node s p v * scaled_matrix_product_expansion node (m - p) v j i := by
  unfold scaled_matrix_product_expansion exists_denominator_dual_derivation_basis
  rw [show (X ^ i * auxiliary_int_polynomial node ^ (j + s) : ℤ[X]) = auxiliary_int_polynomial node ^ s * (X ^ i * auxiliary_int_polynomial node ^ j) by ring,
    taylor_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem scaled_matrix_product_convolution (v : Fin k) (m j i s : ℕ) :
    scaled_matrix_product_expansion node (m + s) v (j + s) i =
      ∑ q ∈ Finset.range (m + 1), exists_denominator_dual_derivation_basis node s (s + q) v * scaled_matrix_product_expansion node (m - q) v j i := by
  rw [matrix_coefficient_convolution, show m + s + 1 = s + (m + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun p hp => by rw [dual_coefficient_eq_zero_of_lt node v (Finset.mem_range.mp hp), zero_mul]),
    zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show m + s - (s + q) = m - q by omega]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.TaylorNodes
