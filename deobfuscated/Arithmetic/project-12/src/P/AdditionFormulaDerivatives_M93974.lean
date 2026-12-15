import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace ideal_factorization_condition_8

theorem quartic_invariant_eq_theta {R : Type} [CommRing R] (a b c d : R) :
    four_term_expression ![a, b, c, d] = theta_quartic_addition_formula ((a - b) ^ 2 - 4 * (c * d)) (a * b) (c * d) := rfl

theorem four_term_expression_smul {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    four_term_expression (c • u) = c ^ 8 * four_term_expression u := by
  simp only [four_term_expression, theta_quartic_addition_formula, Pi.smul_apply, smul_eq_mul]
  ring

theorem normalized_pair_coordinates {R : Type} [CommRing R] (x y : R) :
    exists_bounded_integral_realization (x, y) = ![(x ^ 2 + 3 - 2 * y) ^ 2, (x ^ 2 + 3 + 2 * y) ^ 2, -2 * (x + 1) ^ 4, -32] := rfl

theorem smul_germ_eq_sum {R : Type} [CommRing R] (c a b d e : R) :
    c • ![a, b, d, e] = ![c * a, c * b, c * d, c * e] := by
  funext j
  fin_cases j <;> rfl

theorem four_tuple_congr {R : Type} {a b c d a' b' c' d' : R} (h0 : a = a') (h1 : b = b') (h2 : c = c')
    (h3 : d = d') : ![a, b, c, d] = ![a', b', c', d'] := by
  rw [h0, h1, h2, h3]

def univariate_ring_expression {R : Type} [CommRing R] (X : R) : R :=
  2 * X ^ 8 - 224 * X ^ 6 + 2240 * X ^ 4 - 3584 * X ^ 2 + 512

theorem addition_formula_derivatives {R : Type} [CommRing R] (X p : R) :
    theta_quartic_addition_formula (4 * ((X ^ 4 - 16) ^ 2 - p)) p (64 * X ^ 4) =
      256 * (p - (X - 2) ^ 8) * (p - (X + 2) ^ 8) * (p ^ 2 - p * univariate_ring_expression X + (X ^ 2 + 4) ^ 8) := by
  unfold theta_quartic_addition_formula univariate_ring_expression
  ring

theorem conjugate_eighth_power_product {R : Type} [CommRing R] (X p i : R) (hi : i ^ 2 = -1) :
    (p - (i * X - 2) ^ 8) * (p - (i * X + 2) ^ 8) = p ^ 2 - p * univariate_ring_expression X + (X ^ 2 + 4) ^ 8 := by
  unfold univariate_ring_expression
  linear_combination (X ^ 16 * i ^ 14 - X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10
    + 2 * X ^ 8 * p - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6 + 2240 * X ^ 4 * p
    - 114688 * X ^ 4 - 3584 * X ^ 2 * p - 131072 * X ^ 2 + i ^ 12 * (-X ^ 16 - 32 * X ^ 14)
    + i ^ 10 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12)
    + i ^ 8 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10)
    + i ^ 6 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8)
    + i ^ 4 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10 + 2 * X ^ 8 * p
      - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6)
    + i ^ 2 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8 + 224 * X ^ 6 * p + 57344 * X ^ 6 - 2240 * X ^ 4 * p
      + 114688 * X ^ 4)) * hi

theorem integral_family_over_fraction_field {K : Type} [Field K] [CharZero K] (m p t X i : K) (h : theta_quartic_addition_formula m p t = 0)
    (hm : m = 4 * ((X ^ 4 - 16) ^ 2 - p)) (ht : t = 64 * X ^ 4) (hi : i ^ 2 = -1) :
    ∃ W : K, W ^ 4 = X ^ 4 ∧ p = (W - 2) ^ 8 := by
  subst hm ht
  rw [addition_formula_derivatives, ← conjugate_eighth_power_product X p i hi] at h
  have h_loc_22911 : (256 : K) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, h_loc_22911, false_or] at h
  rcases h with (h | h) | h | h
  · exact ⟨X, rfl, h⟩
  · exact ⟨-X, by ring, by rw [h]; ring⟩
  · exact ⟨i * X, by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, h⟩
  · exact ⟨-(i * X), by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, by rw [h]; ring⟩

theorem exists_local_pairing_coordinates {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 4 → K)
    (hs : ∑ i, v i = 0) (h3 : v 3 = -32) (ho : four_term_expression v = 0) : ∃ P ∈ cubic_coeff_nonneg K, v = exists_bounded_integral_realization P := by
  obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (-v 2 / 2) (by norm_num : 0 < 4)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  rw [Fin.sum_univ_four] at hs
  have h2 : v 2 = -2 * X ^ 4 := by rw [hX]; ring
  have h1 : v 1 = 32 + 2 * X ^ 4 - v 0 := by linear_combination hs - h2 - h3
  have wed_100 : v = ![v 0, 32 + 2 * X ^ 4 - v 0, -2 * X ^ 4, -32] := by
    rw [← h1, ← h2, ← h3]
    funext j
    fin_cases j <;> rfl
  rw [wed_100, quartic_invariant_eq_theta] at ho
  obtain ⟨W, hW, hp⟩ := integral_family_over_fraction_field _ _ _ X i ho (by ring) (by ring) hi
  obtain ⟨x, rfl⟩ : ∃ x, W = x + 1 := ⟨W - 1, by ring⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + x + 2) (by norm_num : 0 < 2)
  have hsum : (x ^ 2 + 3 - 2 * y) ^ 2 + (x ^ 2 + 3 + 2 * y) ^ 2 = 32 + 2 * X ^ 4 := by
    rw [← hW]
    linear_combination 8 * hy
  have height_bound_prod : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
    linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
  have hq : (v 0 - (x ^ 2 + 3 - 2 * y) ^ 2) * (v 0 - (x ^ 2 + 3 + 2 * y) ^ 2) = 0 := by
    linear_combination (-v 0) * hsum + height_bound_prod - hp
  rw [wed_100]
  rcases mul_eq_zero.1 hq with h | h
  · refine ⟨(x, y), hy, ?_⟩
    rw [normalized_pair_coordinates]
    exact four_tuple_congr (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl
  · refine ⟨(x, -y), by show (-y) ^ 2 = x ^ 3 + x + 2; rw [neg_sq]; exact hy, ?_⟩
    rw [normalized_pair_coordinates]
    exact four_tuple_congr (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl

end ideal_factorization_condition_8

theorem ideal_factorization_condition_8 : matrix_row_condition := by
  intro K _ _ _ u
  constructor
  · rintro ⟨hs, ho⟩
    by_cases h3 : u 3 = 0
    · have wed_100 : u = ![u 0, u 1, u 2, 0] := by
        rw [← h3]
        funext j
        fin_cases j <;> rfl
      rw [Fin.sum_univ_four, h3] at hs
      rw [wed_100, ideal_factorization_condition_8.quartic_invariant_eq_theta] at ho
      have h_loc_9582 : (u 0 - u 1) ^ 8 = 0 := by rw [← ho]; unfold theta_quartic_addition_formula; ring
      have hei_103 : u 0 - u 1 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h_loc_9582
      refine ⟨u 0, Or.inl ?_⟩
      conv_lhs => rw [wed_100]
      rw [ideal_factorization_condition_8.smul_germ_eq_sum]
      exact ideal_factorization_condition_8.four_tuple_congr (by ring) (by linear_combination -hei_103)
        (by linear_combination hs + hei_103) (by ring)
    · obtain ⟨c, h_arg_3144⟩ : ∃ c : K, c = -u 3 / 32 := ⟨_, rfl⟩
      have hc : c ≠ 0 := by
        intro h
        rw [h_arg_3144] at h
        apply h3
        linear_combination -32 * h
      have h_le_6051 : (c⁻¹ • u) 3 = -32 := by
        show c⁻¹ * u 3 = -32
        rw [inv_mul_eq_iff_eq_mul₀ hc, h_arg_3144]
        ring
      have hvs : ∑ i, (c⁻¹ • u) i = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs, mul_zero]
      have hvo : four_term_expression (c⁻¹ • u) = 0 := by rw [ideal_factorization_condition_8.four_term_expression_smul, ho, mul_zero]
      obtain ⟨P, hP, coordinate_pair_polynomial_1⟩ := ideal_factorization_condition_8.exists_local_pairing_coordinates _ hvs h_le_6051 hvo
      refine ⟨c, Or.inr ⟨P, hP, ?_⟩⟩
      rw [← coordinate_pair_polynomial_1, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨c, h | ⟨⟨x, y⟩, hP, h⟩⟩ <;> subst h
    · constructor
      · rw [Fin.sum_univ_four]
        show c * 1 + c * 1 + c * (-2) + c * 0 = 0
        ring
      · rw [ideal_factorization_condition_8.four_term_expression_smul, ideal_factorization_condition_8.quartic_invariant_eq_theta]
        unfold theta_quartic_addition_formula
        ring
    · have hy : y ^ 2 = x ^ 3 + x + 2 := hP
      constructor
      · rw [Fin.sum_univ_four, ideal_factorization_condition_8.normalized_pair_coordinates]
        show c * (x ^ 2 + 3 - 2 * y) ^ 2 + c * (x ^ 2 + 3 + 2 * y) ^ 2 + c * (-2 * (x + 1) ^ 4)
          + c * (-32) = 0
        linear_combination (8 * c) * hy
      · rw [ideal_factorization_condition_8.four_term_expression_smul, ideal_factorization_condition_8.normalized_pair_coordinates, ideal_factorization_condition_8.quartic_invariant_eq_theta]
        have hz : theta_quartic_addition_formula (4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8)) ((x + 1 - 2) ^ 8)
            (64 * (x + 1) ^ 4) = 0 := by
          rw [ideal_factorization_condition_8.addition_formula_derivatives]
          simp only [sub_self, mul_zero, zero_mul]
        have hm : ((x ^ 2 + 3 - 2 * y) ^ 2 - (x ^ 2 + 3 + 2 * y) ^ 2) ^ 2 -
            4 * (-2 * (x + 1) ^ 4 * -32) = 4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8) := by
          linear_combination 64 * (x ^ 2 + 3) ^ 2 * hy
        have hp : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
          linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
        have ht : -2 * (x + 1) ^ 4 * -32 = 64 * (x + 1) ^ 4 := by ring
        rw [hm, hp, ht, hz, mul_zero]

end w_arith.PlaneOctic_1
