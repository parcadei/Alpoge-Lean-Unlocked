module

public import P.WeierstrassValue_M10332

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma valuation_add_lt (wed_100 : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x < c)
    (hy : v y < c) : v (x + y) < c :=
  (wed_100 x y).trans_lt (max_lt hx hy)

private lemma abs_add_eq_left_of_lt (wed_100 : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x + y) = v x :=
  wed_100.add_eq_left_of_lt (fun z ↦ v.map_neg z) h

private lemma valuation_sub_le_max_2 (wed_100 : IsNonarchimedean v) (x y : K) : v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using wed_100 x (-y)

private lemma abs_sub_eq_max_of_ne (wed_100 : IsNonarchimedean v) {x y : K} (h : v x ≠ v y) :
    v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, wed_100.add_eq_max_of_ne (fun z ↦ v.map_neg z) (by rwa [v.map_neg]),
    v.map_neg]

theorem elliptic_abs_estimate : weierstrass_prime_hypothesis_1 := by
  classical
  intro h_le_4076 K _ v W wed_100 ⟨hb₂, h_ne_zero_235, h_loc_19943, h_loc_24234, h_arg_13558⟩ P Q computability_principle_3 hba harnack_imaginary_part
  have eva_108 (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨-, -, hroots, house_zero_2, -⟩ :=
    h_le_4076 K v W wed_100 P Q (eva_108 P harnack_imaginary_part) (eva_108 Q (hba.trans_lt harnack_imaginary_part)) _ _ _ _ _ rfl rfl rfl rfl rfl
  set A := v ((P + Q).xRep 0)
  set B := v ((P - Q).xRep 0)
  set β := v W.b₈
  set r := √β with h_arg_5195
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  set s := v (weierstrass_expression W x y)
  set t := v (weierstrass_value W x y)
  set u := v (x - y) ^ 2 with h_arg_9824
  set c : ℝ → ℝ := fun z ↦ max (min z 1) r with hc
  have hpos (R : W.toAffine.Point) : local_point_height v W R = c (v (R.xRep 0)) := rfl
  have hβ : 0 < β := v.pos h_arg_13558
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [h_arg_5195, Real.sqrt_lt' one_pos, one_pow]; exact h_loc_24234
  have h_loc_5812 : r ^ 2 = β := Real.sq_sqrt hβ.le
  have analytic_polynomial_condition_of_special_linear : 0 < b := hr.trans computability_principle_3
  have ha0 : 0 < a := analytic_polynomial_condition_of_special_linear.trans_le hba
  have h_loc_2765 : 0 < a * b := mul_pos ha0 analytic_polynomial_condition_of_special_linear
  have h_lt_291 : β < b := by nlinarith
  have h_loc_12144 : β < b ^ 2 := by nlinarith
  have h_lt_789 : β < a * b := h_loc_12144.trans_le (by nlinarith)
  have h_lt_1109 : a * b < 1 := by nlinarith
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := (wed_100 x y).trans (max_le le_rfl hba)
  have htwo : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using wed_100 1 1
  have ht : t = a * b := by
    have h : weierstrass_value W x y =
        W.b₂ * (x * y) + (2 * (x + y) * (x * y) + W.b₄ * (x + y) + W.b₆) := by
      unfold weierstrass_value
      ring
    have hlead : v (W.b₂ * (x * y)) = a * b := by rw [v.map_mul, hb₂, one_mul, hxy]
    change v (weierstrass_value W x y) = a * b
    rw [h, abs_add_eq_left_of_lt wed_100, hlead]
    rw [hlead]
    refine valuation_add_lt wed_100 (valuation_add_lt wed_100 ?_ ?_) (h_loc_19943.trans_lt h_lt_789)
    · have h2 := mul_le_mul htwo hsum (v.nonneg _) zero_le_one
      rw [v.map_mul, v.map_mul, hxy]
      nlinarith
    · rw [v.map_mul]
      nlinarith [mul_le_mul h_ne_zero_235 hsum (v.nonneg _) hβ.le]
  have h_loc_874 : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) = β := by
    rw [add_comm, abs_add_eq_left_of_lt wed_100]
    refine valuation_add_lt wed_100 ?_ ?_
    · rw [v.map_mul, hxy]
      nlinarith [mul_le_mul_of_nonneg_right h_ne_zero_235 h_loc_2765.le]
    · rw [v.map_mul]
      nlinarith [mul_le_mul h_loc_19943 hsum (v.nonneg _) hβ.le]
  have height_bound_prod : weierstrass_expression W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold weierstrass_expression
    ring
  have hsq : v ((x * y) ^ 2) = (a * b) ^ 2 := by rw [map_pow, hxy]
  have hsle : s ≤ max ((a * b) ^ 2) β := by
    have h := valuation_sub_le_max_2 wed_100 ((x * y) ^ 2) (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈)
    rwa [hsq, h_loc_874, ← height_bound_prod] at h
  have hs0 : 0 ≤ s := v.nonneg _
  set M := max (a * b) (β / (a * b)) with hM
  have hrM : r ≤ M := by
    rcases le_or_gt r (a * b) with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ?_
      rw [le_div_iff₀ h_loc_2765]
      nlinarith
  have hM1 : M < 1 := max_lt h_lt_1109 ((div_lt_one h_loc_2765).2 h_lt_789)
  have hst : c (s / t) = M := by
    rw [ht]
    by_cases eva_108 : (a * b) ^ 2 = β
    · have h_loc_7316 : a * b = r := (pow_left_inj₀ h_loc_2765.le hr.le two_ne_zero).1 (eva_108.trans h_loc_5812.symm)
      have hMr : M = r := by rw [hM, ← eva_108, h_loc_7316, sq, mul_div_cancel_right₀ _ hr.ne', max_self]
      have hsr : s / (a * b) ≤ r := by
        rw [div_le_iff₀ h_loc_2765, h_loc_7316, ← sq, h_loc_5812]
        simpa [← eva_108] using hsle
      rw [hMr, hc]
      exact max_eq_right ((min_le_left _ _).trans hsr)
    · have hseq : s = max ((a * b) ^ 2) β := by
        simp only [s, height_bound_prod]
        rw [abs_sub_eq_max_of_ne wed_100 (by rwa [hsq, h_loc_874]), hsq, h_loc_874]
      rw [hseq, ← max_div_div_right h_loc_2765.le, sq, mul_self_div_self, hc]
      simp only
      rw [min_eq_left hM1.le, max_eq_left hrM]
  have h_exists_14 : ∃ X, c X = b / a ∧
      ({A, B} : Multiset ℝ) = {X, s / t} := by
    rcases hba.lt_or_eq with hlt | heq
    · have hu : u = a ^ 2 := by
        rw [h_arg_9824, sub_eq_add_neg, abs_add_eq_left_of_lt wed_100 (by rwa [v.map_neg])]
      have qua_113 : s < b ^ 2 := hsle.trans_lt (max_lt (by
        rw [mul_pow]
        exact mul_lt_of_lt_one_left (pow_pos analytic_polynomial_condition_of_special_linear 2) (pow_lt_one₀ ha0.le harnack_imaginary_part two_ne_zero)) h_loc_12144)
      refine ⟨t / u, ?_, hroots (by rw [hu]; positivity) ?_⟩
      · have h_lt_886 : b / a < 1 := (div_lt_one ha0).2 hlt
        have h_loc_11864 : t / u = b / a := by
          rw [ht, hu, sq, mul_div_mul_left _ _ ha0.ne']
        rw [h_loc_11864, hc]
        simp only
        rw [min_eq_left h_lt_886.le, max_eq_left (computability_principle_3.le.trans (le_div_self analytic_polynomial_condition_of_special_linear.le ha0 harnack_imaginary_part.le))]
      · rw [hu, ht]
        exact (mul_lt_mul_of_pos_right qua_113 (pow_pos ha0 2)).trans_eq (by ring)
    · have hab : b / a = 1 := by rw [heq, div_self ha0.ne']
      have hc1 (X : ℝ) (hX : 1 ≤ X) : c X = b / a := by
        rw [hab, hc]
        simp only
        rw [min_eq_right hX, max_eq_left hr1.le]
      have hua : u ≤ a ^ 2 := by
        rw [h_arg_9824]
        exact pow_le_pow_left₀ (v.nonneg _) ((valuation_sub_le_max_2 wed_100 x y).trans (max_le le_rfl hba)) 2
      rcases (sq_nonneg (v (x - y))).lt_or_eq with hu0 | hu0
      · have hsa : s < a ^ 2 := hsle.trans_lt (max_lt (by
          rw [mul_pow]
          exact mul_lt_of_lt_one_right (pow_pos ha0 2) (pow_lt_one₀ analytic_polynomial_condition_of_special_linear.le (hba.trans_lt harnack_imaginary_part)
            two_ne_zero)) (heq ▸ h_loc_12144))
        refine ⟨t / u, hc1 _ ?_, hroots hu0 ?_⟩
        · rw [one_le_div hu0, ht, heq, ← sq]
          exact hua
        · calc s * u ≤ s * a ^ 2 := mul_le_mul_of_nonneg_left hua hs0
            _ < a ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right hsa (pow_pos ha0 2)
            _ = t ^ 2 := by rw [ht, heq]; ring
      · exact ⟨1, hc1 1 le_rfl, house_zero_2 hu0.symm (ht ▸ h_loc_2765)⟩
  obtain ⟨X, hX, hAB⟩ := h_exists_14
  have h_loc_19447 : local_point_height v W P = a := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left harnack_imaginary_part.le, max_eq_left (computability_principle_3.trans_le hba).le]
  have h_loc_15753 : local_point_height v W Q = b := by
    rw [hpos, hc]
    simp only
    rw [min_eq_left (hba.trans_lt harnack_imaginary_part).le, max_eq_left computability_principle_3.le]
  rw [local_point_pair_condition, h_loc_19447, h_loc_15753, min_eq_right hba, max_eq_left hba, hpos (P + Q), hpos (P - Q)]
  simpa [hX, hst] using congrArg (Multiset.map c) hAB

end Corollaries_1
