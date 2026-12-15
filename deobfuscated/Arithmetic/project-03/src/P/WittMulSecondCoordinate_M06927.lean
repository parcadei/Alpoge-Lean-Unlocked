module

public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

private theorem witt_add_one_formula :
    WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) - compare_local_sections p (X (0, 0)) (X (1, 0)) := by
  have key := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittAdd, WittVector.wittAdd_zero, add_pow_prime_with_correction hp.out] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

private theorem witt_mul_second_coordinate :
    WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have key := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
    rename_X, map_natCast] at key
  rw [← WittVector.wittMul, WittVector.wittMul_zero] at key
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0) ?_
  linear_combination key

theorem prime_ring_identity : witt_coeff_one_frobenius_derivation := by
  intro p _ K _ _
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [WittVector.add_coeff, witt_add_one_formula, WittVector.peval, map_sub, ← AlgHom.coe_toRingHom,
      map_compare_local_sections]
    simp [Function.uncurry]
  · rw [WittVector.mul_coeff, witt_mul_second_coordinate]
    simp [WittVector.peval, Function.uncurry]

end w_arith.AbelianHeights_1.valuation_level_condition
