module

public import P.FractionalLinearDifference_M62941
public import P.HeightInvariantUnderFieldAut_M52888
public import P.HeightMulLe_M99787

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open AbcStatement_1

private theorem complex_dist_sq_eq_conjugate_product {F : Type} [Field F] [CharZero F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ)
    (hφ : ∀ x, φ (τ x) = starRingEnd ℂ (φ x)) (x y : F) :
    ((dist (φ x) (φ y) : ℝ) : ℂ) ^ 2 = φ ((x - y) * τ (x - y)) := by
  rw [map_mul, hφ, Complex.mul_conj, Complex.normSq_eq_norm_sq, map_sub, dist_eq_norm]
  push_cast
  rfl

theorem number_field_log_estimate_11 : field_extension_condition_23 := by
  intro log_height_rat_cast_le_1 F _ _ τ φ hφ b x y hx hy ⟨t, hdist⟩
  refine ⟨t, (log_height_rat_cast_le_1 F t (2 * b + 1)).2 ?_, hdist⟩
  have hsq : (t : F) ^ 2 = (x - y) * τ (x - y) := by
    apply φ.injective
    rw [← complex_dist_sq_eq_conjugate_product τ φ hφ, hdist, map_pow, map_ratCast]
    push_cast
    rfl
  have ten_101 := Corollaries_1.ht_pow (t : F) 2
  have hmul := Corollaries_1.height_mul_le_2 (x - y) (τ (x - y))
  have hsub := Corollaries_1.height_sub_le_1 x y
  rw [hsq, Nat.cast_ofNat] at ten_101
  rw [height_invariant_under_field_aut F τ] at hmul
  have exh_100 := Real.log_two_lt_d9
  push_cast
  linarith

end Corollaries_1.NumberFieldPolynomials_4
