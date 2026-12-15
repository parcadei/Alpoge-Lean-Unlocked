module
public import P.DiagonalBound_M89310
public import P.IntegerRingPolynomialCriterion_M94846

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial

private theorem integer_ideal_condition_square (n : ℤ) : integer_ideal_condition (n ^ 2) := fun _ hp hdvd =>
  pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd) 2

private theorem quadratic_sequence_identity (x : ℕ → ℤ) (M : ℕ)
    (hx : ∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) :
    ∀ i < M, x i ^ 2 = (i : ℤ) ^ 2 + (x 1 ^ 2 - x 0 ^ 2 - 1) * i + x 0 ^ 2
  | 0, _ => by ring
  | 1, _ => by push_cast; ring
  | i + 2, hi => by
    have h₀ := quadratic_sequence_identity x M hx i (by omega)
    have h₁ := quadratic_sequence_identity x M hx (i + 1) (by omega)
    push_cast at h₀ h₁ ⊢
    linear_combination hx i hi + 2 * h₁ - h₀

private theorem integer_ring_bound_of_discriminant_bound {G : ℕ → ℕ} (hG : uniform_solution_bound G) :
    field_polynomial_bound_condition_2 G := by
  intro r hr f hfm hfd pairing_sub_left ten_101
  refine hG r f 1 hfm.isPrimitive (hfd ▸ hr) hfd.le
    ((integer_ring_polynomial_criterion f hfm).mp pairing_sub_left) one_ne_zero (one_dvd _) fun i hi => ?_
  exact Or.inr fun p hp projection_intertwines_matrix _ => ten_101 i hi p hp projection_intertwines_matrix

private theorem quadratic_bound_of_integer_ring_bound {G : ℕ → ℕ} (hG : field_polynomial_bound_condition_2 G) :
    uniform_integer_condition (G 2) := by
  intro M hM x hx
  have hsq := quadratic_sequence_identity x M hx
  generalize x 1 ^ 2 - x 0 ^ 2 - 1 = a at hsq
  generalize x 0 ^ 2 = b at hsq
  have exists_weighted_homogeneous_monic_relation : (X ^ 2 + C a * X + C b : ℤ[X]).degree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + C a * X + C b : ℤ[X]).Monic := by monicity!
  have hdisc : (X ^ 2 + C a * X + C b : ℤ[X]).discr = 0 := by
    by_contra h
    refine hG 2 one_le_two _ hmonic (natDegree_eq_of_degree_eq_some exists_weighted_homogeneous_monic_relation)
      ((integer_ring_polynomial_criterion _ hmonic).2 h) fun i hi => ?_
    have := hsq i (by omega)
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [show (i : ℤ) ^ 2 + a * i + b = x i ^ 2 by linear_combination -this]
    exact integer_ideal_condition_square _
  rw [discr_of_degree_eq_two exists_weighted_homogeneous_monic_relation] at hdisc
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hdisc
  norm_num at hdisc
  obtain ⟨c, rfl⟩ : Even a :=
    (Int.even_pow' two_ne_zero).mp ⟨2 * b, by linear_combination hdisc⟩
  have hb : b = c ^ 2 :=
    mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by linear_combination -hdisc)
  exact ⟨c, fun i hi => by rw [hsq i hi, hb]; ring⟩

theorem integral_polynomial_field_condition_1 : number_field_polynomial_bound_40 := fun _ hG =>
  have hP := integer_ring_bound_of_discriminant_bound hG
  ⟨hP, quadratic_bound_of_integer_ring_bound hP⟩

end Corollaries_1.NumberFieldPolynomials_4
