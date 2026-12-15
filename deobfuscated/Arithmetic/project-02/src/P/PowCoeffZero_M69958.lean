module

public import P.PolynomialAtlasIndexCondition_M01166

public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

private lemma pow_coeff_zero (x : WittVector p k) (m : ℕ) : (x ^ m).coeff 0 = x.coeff 0 ^ m := by
  simpa using map_pow WittVector.constantCoeff x m

variable [CharP k p]

private lemma witt_mul_coeff_one_3 (hW : witt_add_mul_linear_coeff_formulas) (x y : WittVector p k) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [(hW p k x y).2, CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

private lemma witt_coordinate_mul (hW : witt_add_mul_linear_coeff_formulas) {x y : WittVector p k} (hx : x.coeff 0 ≠ 0)
    (hy : y.coeff 0 ≠ 0) : witt_coordinate p (x * y) = witt_coordinate p x + witt_coordinate p y := by
  simp only [witt_coordinate, witt_mul_coeff_one_3 hW, WittVector.mul_coeff_zero]
  field_simp
  ring

private lemma witt_coordinate_pow (hW : witt_add_mul_linear_coeff_formulas) {x : WittVector p k} (hx : x.coeff 0 ≠ 0) (m : ℕ) :
    witt_coordinate p (x ^ m) = m * witt_coordinate p x := by
  induction m with
  | zero => simp [witt_coordinate]
  | succ m ih =>
    rw [pow_succ, witt_coordinate_mul hW (by rw [pow_coeff_zero]; exact pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem prime_absolute_value_condition_9 : global_absolute_value_condition_8 := by
  intro hW p _ k _ _ u y y' ρ m n hu hρ hy
  have hy₀ : y.coeff 0 * y'.coeff 0 = u.coeff 0 := by rw [← WittVector.mul_coeff_zero, hy]
  have hy0 : y.coeff 0 ≠ 0 := left_ne_zero_of_mul (hy₀ ▸ hu)
  have h_ne_zero_1007 : y'.coeff 0 ≠ 0 := right_ne_zero_of_mul (hy₀ ▸ hu)
  have h_le_1312 : ρ.coeff 0 * u.coeff 0 ^ m = u.coeff 0 ^ n * y.coeff 0 := by
    rw [← pow_coeff_zero, ← pow_coeff_zero, ← WittVector.mul_coeff_zero,
      ← WittVector.mul_coeff_zero, hρ]
  have h_lt_505 : ρ.coeff 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at h_le_1312
    exact mul_ne_zero (pow_ne_zero _ hu) hy0 h_le_1312.symm
  have hL := congrArg (witt_coordinate p) hρ
  rw [witt_coordinate_mul hW h_lt_505 (by rw [pow_coeff_zero]; exact pow_ne_zero _ hu),
    witt_coordinate_mul hW (by rw [pow_coeff_zero]; exact pow_ne_zero _ hu) hy0,
    witt_coordinate_pow hW hu, witt_coordinate_pow hW hu] at hL
  have h_loc_1812 : witt_coordinate p ρ = (n - m) * witt_coordinate p u + witt_coordinate p y := by linear_combination hL
  rw [h_loc_1812]
  simp only [witt_coordinate]
  rw [← hy₀]
  field_simp
  ring

end w_arith.scalar_extension_condition_1.FramePoleData
