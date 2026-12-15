module

public import P.PolynomialAtlasIndexCondition_M01166

@[expose] public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open MvPolynomial WittVector

private theorem map_compare_local_sections {p : ℕ} {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) : f (compare_local_sections p a b) = compare_local_sections p (f a) (f b) := by
  simp [compare_local_sections, map_sum, -Nat.cast_div]

variable (p : ℕ) [hp : Fact p.Prime]

private theorem auxiliary_mv_polynomial_ne_zero : (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem witt_add_one_formula (hc : prime_mul_compare_local_sections) :
    wittAdd p 1 = X (0, 1) + X (1, 1) + compare_local_sections p (X (0, 0)) (X (1, 0)) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) + X 1) 1
  have h0 := wittAdd_zero p
  apply mul_left_cancel₀ (auxiliary_mv_polynomial_ne_zero p)
  rw [mul_add, mul_add, hc p hp.out]
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittAdd at h0 ⊢
  rw [h0] at h
  linear_combination h

private theorem witt_mul_second_coordinate :
    wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1) 1
  have h0 := wittMul_zero p
  apply mul_left_cancel₀ (auxiliary_mv_polynomial_ne_zero p)
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittMul at h0 ⊢
  rw [h0] at h
  linear_combination h

theorem absolute_value_polynomial_estimate_1 : number_field_absolute_value_condition_54 := by
  intro hc p _ R _ x y
  constructor
  · simp [add_coeff, witt_add_one_formula p hc, peval, Function.uncurry, map_compare_local_sections]
  · simp [mul_coeff, witt_mul_second_coordinate p, peval, Function.uncurry]

end w_arith.scalar_extension_condition_1.FramePoleData
