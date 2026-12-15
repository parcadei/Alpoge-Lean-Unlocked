module
public import P.PolynomialAtlasIndexCondition_M01166

public section

namespace w_arith.scalar_extension_condition_1.FramePoleData

open Polynomial

private theorem map_compare_local_sections (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) : f (compare_local_sections p a b) = compare_local_sections p (f a) (f b) := by
  simp only [compare_local_sections, map_neg, map_sum, map_mul, map_pow, map_natCast]

private theorem compare_sections_mul (p : ℕ) {R : Type} [CommRing R] (c a b : R) :
    compare_local_sections p (c * a) (c * b) = c ^ p * compare_local_sections p a b := by
  simp only [compare_local_sections, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
  rw [← Nat.add_sub_cancel' (Finset.mem_Ioo.1 hm).2.le, pow_add, Nat.add_sub_cancel_left]
  ring

private theorem nat_degree_compare_sections_le (p : ℕ) {R : Type} [CommRing R] (b d : R) :
    (compare_local_sections p (X - C b) (C d)).natDegree ≤ p := by
  rw [compare_local_sections, natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [← C_pow]
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_natCast, zero_add]
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_sub_C_le b)).trans
    (by have := (Finset.mem_Ioo.1 hm).2; omega))

private theorem prime_polynomial_identity_1 (hmul : prime_mul_compare_local_sections) {p : ℕ} (hp : p.Prime) :
    let r : MvPolynomial (Fin 3) ℤ := .X 0
    let b : MvPolynomial (Fin 3) ℤ := .X 1
    let s : MvPolynomial (Fin 3) ℤ := .X 2
    compare_local_sections p r b = compare_local_sections p b r ∧
      compare_local_sections p r b + compare_local_sections p s (r + b) = compare_local_sections p s r + compare_local_sections p (s + r) b := by
  intro r b s
  have hp0 : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h := hmul p hp (MvPolynomial (Fin 3) ℤ)
  refine ⟨mul_left_cancel₀ hp0 ?_, mul_left_cancel₀ hp0 ?_⟩
  · rw [h, h]; ring
  · rw [mul_add, mul_add, h, h, h, h]; ring

theorem number_field_absolute_value_bound_34 : absolute_value_extension_condition_1 := by
  intro hmul p hp R _
  obtain ⟨hsymm, h_loc_19198⟩ := prime_polynomial_identity_1 hmul hp
  refine ⟨fun S _ f a b => map_compare_local_sections p f a b, fun a b => ?_, compare_sections_mul p,
    fun r b s => ?_, nat_degree_compare_sections_le p⟩
  · simpa [map_compare_local_sections] using congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, 0]) hsymm
  · have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![r, b, s]) h_loc_19198
    simp only [map_add, map_compare_local_sections] at h
    simpa using h

end w_arith.scalar_extension_condition_1.FramePoleData
