module
public import P.PrimeDegreeCutoff_M24121

@[expose] public section

namespace Corollaries_1

open Real WeierstrassCurve

private theorem log_two_le_weierstrass_height (A B : ℤ) : Real.log 2 ≤ weierstrass_height_1 A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

private theorem normalized_log_norm_sum_nonneg (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, Real.log p :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

private theorem naive_height_le_of_prime_support {c : ℝ}
    (hc : prime_polynomial_real_bound c) {A B : ℤ} (hd : weierstrass_invariant A B ≠ 0) (S : Finset ℕ)
    (Q : weierstrass_model A B) (hQ : is_affine_s_integral S Q) :
    Q.naiveHeight ≤ c * (1 + weierstrass_height_1 A B + ∑ p ∈ S, Real.log p) := by
  cases Q with
  | zero => exact hQ.elim
  | some x y h =>
    have h_loc_5482 : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := (Affine.equation_iff x y).mp h.1
      simpa [curve_of_invariants] using h1
    rw [Affine.Point.naiveHeight_eq_logHeight₁]
    simpa [Affine.Point.xRep] using hc A B hd S x y h_loc_5482 hQ

theorem weierstrass_prime_condition_16 : prime_polynomial_divisibility_condition := by
  intro c D hH h_loc_17484 hSup h_arg_9440 A B hd hR P hP S n hn
  obtain ⟨hD0, hL⟩ := h_arg_9440
  have hD : (0 : ℝ) < D := one_div_pos.mp hD0
  set J := weierstrass_height_1 A B
  set s := ∑ p ∈ S, Real.log p
  have h_loc_1625 : Real.log 2 ≤ J := log_two_le_weierstrass_height A B
  have exh_100 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h_loc_13850 : (2 : ℝ) / 3 < J := lt_of_lt_of_le exh_100 h_loc_1625
  have blo_104 : 0 < J := by linarith
  have hs : 0 ≤ s := normalized_log_norm_sum_nonneg S
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hX : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have h_loc_9582 : ((weierstrass_bound : ℕ) : ℝ) = 8 := by norm_num [weierstrass_bound]
  have h_loc_13741 : binary_map_height (n • P) = (n : ℝ) ^ 2 * binary_map_height P := hH.2.1 A B hd P n
  have hei_109 : 1 / (D : ℝ) * J ≤ binary_map_height P := hL A B hd hR P hP
  have h_loc_8553 : binary_map_height (n • P) ≤ (n • P).naiveHeight + 8 * J := by
    have := (abs_le.mp (h_loc_17484 A B hd (n • P))).2
    rw [h_loc_9582] at this
    linarith
  have h_loc_17151 := naive_height_le_of_prime_support hSup hd S (n • P) hn
  have h3 : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) ≤ (n : ℝ) ^ 2 * binary_map_height P :=
    mul_le_mul_of_nonneg_left hei_109 hX
  have h_loc_3471 : (n : ℝ) ^ 2 * J ≤ D * (2 * c * (1 + J + s) + 8 * J) := by
    have he : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) = (n : ℝ) ^ 2 * J / D := by
      field_simp
    rw [he, div_le_iff₀ hD] at h3
    nlinarith
  have hlo_102 : 2 * c * (1 + J + s) + 8 * J ≤ (7 * c + 8) * (J + s) := by
    nlinarith [mul_nonneg hc hs, mul_le_mul_of_nonneg_left h_loc_13850.le hc]
  have hgoal : ((7 * c + 8 : ℝ)) * D * (1 + s / J) = (7 * c + 8) * D * (J + s) / J := by
    field_simp
  push_cast
  rw [h_loc_9582, hgoal, le_div_iff₀ blo_104]
  nlinarith [mul_le_mul_of_nonneg_left hlo_102 hD.le]

end Corollaries_1
