module
public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private theorem compare_local_sections_comm (hp : p.Prime) (a b : R) :
    compare_local_sections p a b = compare_local_sections p b a := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := add_pow_prime_with_correction hp a b
  have h₂ := add_pow_prime_with_correction hp b a
  rw [add_comm b a] at h₂
  linear_combination h₂ - h₁

private theorem compare_local_sections_cocycle (hp : p.Prime) (a b c : R) :
    compare_local_sections p a b + compare_local_sections p (a + b) c = compare_local_sections p b c + compare_local_sections p a (b + c) := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := add_pow_prime_with_correction hp a b
  have h₂ := add_pow_prime_with_correction hp (a + b) c
  have h₃ := add_pow_prime_with_correction hp b c
  have h₄ := add_pow_prime_with_correction hp a (b + c)
  rw [add_assoc] at h₂
  linear_combination h₃ + h₄ - h₁ - h₂

private theorem compare_local_sections_mul (hp : p.Prime) (a b c : R) :
    compare_local_sections p (c * a) (c * b) = c ^ p * compare_local_sections p a b := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := add_pow_prime_with_correction hp (c * a) (c * b)
  have h₂ := add_pow_prime_with_correction hp a b
  rw [← mul_add, mul_pow, mul_pow, mul_pow] at h₁
  linear_combination c ^ p * h₂ - h₁

theorem polynomial_atlas_1 : polynomial_atlas_index_condition := by
  intro p hp K _ a b c
  let φ := eval₂Hom (Int.castRingHom K) ![a, b, c]
  have hX : ∀ i, φ (X i) = ![a, b, c] i := fun i => eval₂Hom_X' _ _ _
  have h₁ := congrArg φ (compare_local_sections_comm hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1))
  have h₂ := congrArg φ (compare_local_sections_cocycle hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  have h₃ := congrArg φ (compare_local_sections_mul hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  simp only [map_add, map_mul, map_pow, map_compare_local_sections, hX] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end w_arith.AbelianHeights_1.valuation_level_condition
