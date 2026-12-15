module
public import P.WeierstrassAdditionCoordinateIdentity_M61370

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma le_one_of_mul_le_self {b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0)
    (h : b * c ≤ c) : b ≤ 1 := by
  have h' := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hc, mul_one] at h'

open Classical in
theorem integral_x_add_of_nonintegral_left (hW : ShortWeierstrassForm val W) {P Q : W.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hxP : 1 < val (P.xRep 0)) (hxQ : val (Q.xRep 0) ≤ 1) :
    val ((P + Q).xRep 0) ≤ 1 := by
  set x := P.xRep 0 with h_arg_5451
  set y := Q.xRep 0 with h_arg_14383
  set a := val x with h_arg_1638
  have harnack_imaginary_part : 1 ≤ a := hxP.le
  have hya : val y ≤ a := hxQ.trans harnack_imaginary_part
  have hyx : val y < val x := hxQ.trans_lt hxP
  have hxy : x ≠ y := fun h => hyx.ne (by rw [h])
  have ha0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans hxP)
  have idempotent_1 : a ≤ a * a := le_mul_of_one_le_left' harnack_imaginary_part
  have h_le_7340 : 1 ≤ a * a := harnack_imaginary_part.trans idempotent_1
  have h2 : val (2 : K) = 1 := hW.quadratic_discr_eq_leading_mul_diff_sq
  have h4 : val (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, hW.a₁_eq, hW.a₂_eq]
  have h_ne_zero_235 : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄, hW.a₁_eq, hW.a₃_eq]
  have h_loc_19943 : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆, hW.a₃_eq]
  have h_loc_24234 : W.b₈ = -W.a₄ ^ 2 := by
    simp [WeierstrassCurve.b₈, hW.a₁_eq, hW.a₂_eq, hW.a₃_eq]
  have hsum : val (x + y) ≤ a := Valuation.map_add_le _ le_rfl hya
  have height_bound_prod : val (x * y) ≤ a := by
    rw [map_mul]
    simpa using mul_le_mul' (le_refl a) hxQ
  have h_loc_11312 : val (2 * W.a₄) ≤ 1 := by rw [map_mul, h2, one_mul]; exact hW.val_a_four_le_one
  have h_le_7777 : val (4 * W.a₆) ≤ 1 := by rw [map_mul, h4, one_mul]; exact hW.val_a_six_le_one
  have hs : val (weierstrass_value W x y) ≤ a * a := by
    unfold weierstrass_value
    rw [hb₂, h_ne_zero_235, h_loc_19943]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, h2, one_mul]
      exact mul_le_mul' hsum height_bound_prod
    · simp
    · rw [map_mul]
      exact (mul_le_mul' h_loc_11312 hsum).trans (by rw [one_mul]; exact idempotent_1)
    · exact h_le_7777.trans h_le_7340
  have ht : val (weierstrass_expression W x y) ≤ a * a := by
    unfold weierstrass_expression
    rw [h_ne_zero_235, h_loc_19943, h_loc_24234]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      exact mul_le_mul' height_bound_prod height_bound_prod
    · rw [map_mul]
      exact (mul_le_mul' h_loc_11312 height_bound_prod).trans (by rw [one_mul]; exact idempotent_1)
    · rw [map_mul]
      exact (mul_le_mul' h_le_7777 hsum).trans (by rw [one_mul]; exact idempotent_1)
    · rw [Valuation.map_neg, map_pow, sq]
      exact (mul_le_mul' hW.val_a_four_le_one hW.val_a_four_le_one).trans (by rw [one_mul]; exact h_le_7340)
  have hU : val ((x - y) ^ 2) = a * a := by
    rw [map_pow, sq, Valuation.map_sub_eq_of_lt_left _ hyx]
  have h_mem_1629 : a * a ≠ 0 := mul_ne_zero ha0 ha0
  obtain ⟨hr₁, hr₂⟩ := weierstrass_addition_coordinate_identity W hP hQ hxy
  set X := (P + Q).xRep 0
  set X' := (P - Q).xRep 0
  have h_loc_12064 : val (X + X') ≤ 1 := by
    refine le_one_of_mul_le_self h_mem_1629 ?_
    rw [← hU, ← map_mul, hr₁, hU]
    exact hs
  have h_le_7374 : val (X * X') ≤ 1 := by
    refine le_one_of_mul_le_self h_mem_1629 ?_
    rw [← hU, ← map_mul, hr₂, hU]
    exact ht
  by_contra hX
  rw [not_le] at hX
  by_cases hXe : val X' = val X
  · rw [map_mul, hXe] at h_le_7374
    exact (one_lt_mul'' hX hX).not_ge h_le_7374
  · rw [Valuation.map_add_of_distinct_val _ (Ne.symm hXe)] at h_loc_12064
    exact (hX.trans_le (le_max_left _ _)).not_ge h_loc_12064

open Classical in
theorem is_integral_point.fg_adjoin_and_is_transcendence_basis (hW : ShortWeierstrassForm val W) {S T : W.toAffine.Point}
    (hS : is_integral_point val S) (hT : is_integral_point val T) :
    is_integral_point val (S - T) := by
  rcases hT with rfl | hT
  · simpa using hS
  have adj_101 : T ≠ 0 := by
    rintro rfl
    simp at hT
  by_contra hST
  unfold is_integral_point at hST
  push Not at hST
  obtain ⟨h_le_1008, h_arg_11377⟩ := hST
  rcases hS with rfl | hS
  · rw [zero_sub, Affine.Point.xRep_neg] at h_arg_11377
    exact hT.not_ge h_arg_11377
  · have e : T + (S - T) = S := by abel
    have h := integral_x_add_of_nonintegral_left hW            adj_101 h_le_1008 hT h_arg_11377
    rw [e] at h
    exact hS.not_ge h

end Corollaries_1
