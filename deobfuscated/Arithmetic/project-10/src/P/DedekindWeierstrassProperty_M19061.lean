module

public import P.WeierstrassValue_M10332

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma valuation_add_le (wed_100 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x + y) ≤ c :=
  (wed_100 x y).trans (max_le hx hy)

private lemma nonarchimedean_sub_le_of_le_of_le (wed_100 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x - y) ≤ c := by
  rw [sub_eq_add_neg]
  exact valuation_add_le wed_100 hx (by rwa [v.map_neg])

private lemma valuation_sub_eq_of_lt_2 (wed_100 : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]
  exact IsNonarchimedean.add_eq_left_of_lt (f_neg := fun z ↦ v.map_neg z)
    (h_lt := by rwa [v.map_neg]) (hna := wed_100)

theorem dedekind_weierstrass_property : weierstrass_model_hypothesis_1 := by
  classical
  intro h_le_4076 K _ v W wed_100 ⟨hb₂, h_ne_zero_235, h_loc_19943, h_loc_24234, h_arg_13558⟩ P Q hP hQ
  set β := v W.b₈
  set r := √β with h_arg_5195
  have hβ : 0 < β := v.pos h_arg_13558
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [h_arg_5195, Real.sqrt_lt' one_pos, one_pow]; exact h_loc_24234
  have h_loc_5812 : r ^ 2 = β := Real.sq_sqrt hβ.le
  have h_loc_20098 : β ≤ r := by nlinarith
  have hpos : ∀ R, local_point_height v W R = max (min (v (R.xRep 0)) 1) r := fun _ ↦ rfl
  set q := max (v (Q.xRep 0)) r
  have hrq : r ≤ q := le_max_right _ _
  have tangent_size_one_of_height_axioms : q < 1 := max_lt hQ hr1
  have hq : 0 < q := hr.trans_le hrq
  have h_loc_15753 : local_point_height v W Q = q := by rw [hpos, min_eq_left hQ.le]
  suffices h : local_point_height v W (P + Q) = q ∧ local_point_height v W (P - Q) = q by
    have h_loc_19447 : local_point_height v W P = 1 := by rw [hpos, min_eq_right hP, max_eq_left hr1.le]
    have h_lt_138 : β / q ≤ q := by
      rw [div_le_iff₀ hq]
      nlinarith [mul_le_mul hrq hrq hr.le hq.le]
    rw [local_point_pair_condition, h.1, h.2, h_loc_19447, h_loc_15753, min_eq_right tangent_size_one_of_height_axioms.le, max_eq_left tangent_size_one_of_height_axioms.le, div_one,
      one_mul, max_eq_left h_lt_138]
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [zero_add, zero_sub, hpos (-Q), Affine.Point.xRep_neg, ← hpos]
    exact ⟨h_loc_15753, h_loc_15753⟩
  have h_ne_zero_368 : Q ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hQ
  obtain ⟨hi, hii, -, -, -⟩ := h_le_4076 K v W wed_100 P Q hP0 h_ne_zero_368 _ _ _ _ _ rfl rfl rfl rfl rfl
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  have hb : 0 ≤ b := v.nonneg y
  have hba : b < a := hQ.trans_le hP
  have ha : 0 < a := hb.trans_lt hba
  have polynomial_differentiation : a ≤ a ^ 2 := by nlinarith
  have h_le_8001 : 1 ≤ a ^ 2 := by nlinarith
  have hab : a * b ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hba.le ha.le]
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := valuation_add_le wed_100 le_rfl hba.le
  have hu : v (x - y) ^ 2 = a ^ 2 := by rw [valuation_sub_eq_of_lt_2 wed_100 hba]
  have hu0 : 0 < v (x - y) ^ 2 := by rw [hu]; positivity
  have h_loc_874 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) ≤ β * a ^ 2 := by
    refine valuation_add_le wed_100 (valuation_add_le wed_100 ?_ ?_) (le_mul_of_one_le_right hβ.le h_le_8001)
    · rw [v.map_mul, hxy]
      exact (mul_le_mul_of_nonneg_right h_ne_zero_235 (mul_nonneg ha.le hb)).trans
        (mul_le_mul_of_nonneg_left hab hβ.le)
    · rw [v.map_mul]
      exact (mul_le_mul h_loc_19943 hsum (v.nonneg _) hβ.le).trans (mul_le_mul_of_nonneg_left polynomial_differentiation hβ.le)
  have height_bound_prod : weierstrass_expression W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold weierstrass_expression
    ring
  have htwo : v 2 ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact valuation_add_le wed_100 v.map_one.le v.map_one.le
  have ht : v (weierstrass_value W x y) ≤ q * v (x - y) ^ 2 := by
    have hbq : b ≤ q := le_max_left _ _
    have h_le_34 : a ^ 2 * b ≤ a ^ 2 * q := mul_le_mul_of_nonneg_left hbq (sq_nonneg a)
    rw [hu]
    unfold weierstrass_value
    refine valuation_add_le wed_100 (valuation_add_le wed_100 (valuation_add_le wed_100 ?_ ?_) ?_) ?_
    · rw [v.map_mul, v.map_mul, hxy]
      have := mul_le_mul_of_nonneg_right (mul_le_mul htwo hsum (v.nonneg _) zero_le_one)
        (mul_nonneg ha.le hb)
      linarith
    · rw [v.map_mul, hxy, hb₂, one_mul]
      linarith [mul_le_mul_of_nonneg_left hbq ha.le, mul_le_mul_of_nonneg_right polynomial_differentiation hq.le]
    · rw [v.map_mul]
      linarith [mul_le_mul h_ne_zero_235 hsum (v.nonneg _) hβ.le, mul_le_mul h_loc_20098 polynomial_differentiation ha.le hr.le,
        mul_le_mul_of_nonneg_right hrq (sq_nonneg a)]
    · linarith [le_mul_of_one_le_right hq.le h_le_8001]
  rcases lt_or_ge r b with computability_principle_3 | h_loc_19016
  · have hqb : q = b := max_eq_left computability_principle_3.le
    have h_loc_12144 : β < b ^ 2 := by nlinarith [mul_lt_mul'' computability_principle_3 computability_principle_3 hr.le hr.le]
    have hs : v (weierstrass_expression W x y) = q ^ 2 * v (x - y) ^ 2 := by
      rw [height_bound_prod, valuation_sub_eq_of_lt_2 wed_100, map_pow, hxy, hu, hqb]
      · ring
      · rw [map_pow, hxy]
        linarith [mul_lt_mul_of_pos_left h_loc_12144 (pow_pos ha 2)]
    obtain ⟨hA, hB⟩ := hi q hq hu0 hs ht
    rw [hpos, hpos, hA, hB, min_eq_left tangent_size_one_of_height_axioms.le, max_eq_left hrq]
    exact ⟨rfl, rfl⟩
  · have hqr : q = r := max_eq_right h_loc_19016
    have hs : v (weierstrass_expression W x y) ≤ q ^ 2 * v (x - y) ^ 2 := by
      rw [height_bound_prod, hu, hqr, h_loc_5812]
      refine nonarchimedean_sub_le_of_le_of_le wed_100 ?_ (by linarith)
      have hb2 : b ^ 2 ≤ β := by nlinarith [mul_le_mul h_loc_19016 h_loc_19016 hb hr.le]
      rw [map_pow, hxy]
      linarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)]
    obtain ⟨hA, hB⟩ := hii q hq hu0 hs ht
    have h_loc_20747 : ∀ R : W.toAffine.Point, v (R.xRep 0) ≤ q → local_point_height v W R = q := by
      intro R hR
      rw [hpos, max_eq_right ((min_le_left _ _).trans (hR.trans hqr.le)), hqr]
    exact ⟨h_loc_20747 _ hA, h_loc_20747 _ hB⟩

end Corollaries_1
