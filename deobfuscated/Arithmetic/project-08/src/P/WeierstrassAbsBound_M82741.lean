module

public import P.WeierstrassValue_M10332

public section

namespace Corollaries_1

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarchimedean_sub_le_max_2 (wed_100 : IsNonarchimedean v) (x y : K) :
    v (x - y) ≤ max (v x) (v y) := by
  simpa [sub_eq_add_neg] using wed_100 x (-y)

private lemma weierstrass_bivariate_valuation_bounds (wed_100 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : absolute_value_weierstrass_curve_condition v W) {x y : K} (hx : v x < 1) (hy : v y ≤ √(v W.b₈)) :
    v (weierstrass_expression W x y) = v W.b₈ ∧ v (weierstrass_value W x y) ≤ max (v x * v y) (v W.b₈) := by
  obtain ⟨hb₂, h_ne_zero_235, h_loc_19943, h_arg_7893, h_loc_24234⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos h_loc_24234
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : √(v W.b₈) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h_arg_7893
  have ha := v.nonneg x
  have hb := v.nonneg y
  have hs1 : v (x + y) < 1 := (wed_100 x y).trans_lt (max_lt hx (hy.trans_lt hr1))
  have hs0 := v.nonneg (x + y)
  have h2 : v 2 ≤ 1 := by simpa [one_add_one_eq_two] using wed_100 1 1
  have hab : v x * v y < √(v W.b₈) := by nlinarith
  have h_loc_2765 := mul_nonneg ha hb
  have h_lt_1109 : v x * v y < 1 := hab.trans hr1
  have h_mem_588 : v ((x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y)) < v (-W.b₈) := by
    rw [v.map_neg]
    refine (nonarchimedean_sub_le_max_2 wed_100 _ _).trans_lt
      (max_lt ((nonarchimedean_sub_le_max_2 wed_100 _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · simp only [map_pow, map_mul]
      nlinarith [mul_self_lt_mul_self h_loc_2765 hab]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₄]
    · simp only [map_mul]
      nlinarith [v.nonneg W.b₆]
  refine ⟨?_, ?_⟩
  · have h := wed_100.add_eq_right_of_lt (fun z ↦ v.map_neg z) h_mem_588
    rwa [v.map_neg, ← sub_eq_add_neg] at h
  · rw [weierstrass_value]
    refine (wed_100 _ _).trans (max_le ((wed_100 _ _).trans (max_le ((wed_100 _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · simp only [map_mul]
      have h2s := mul_le_mul h2 hs1.le hs0 zero_le_one
      exact le_max_of_le_left (by nlinarith [v.nonneg (2 : K)])
    · simp only [map_mul, hb₂, one_mul]
      exact le_max_left _ _
    · simp only [map_mul]
      exact le_max_of_le_right (by nlinarith [v.nonneg W.b₄])
    · exact le_max_of_le_right h_loc_19943

theorem weierstrass_abs_bound : weierstrass_global_condition_2 := by
  unfold weierstrass_global_condition_2 weierstrass_local_hypothesis_1
  intro h_le_4076 K _ v W wed_100 hW P Q hP hQ
  obtain ⟨hs, ht⟩ := weierstrass_bivariate_valuation_bounds wed_100 hW hP hQ
  have hβ : 0 < v W.b₈ := v.pos hW.2.2.2.2
  have h_le_1699 : v W.b₈ < 1 := hW.2.2.2.1
  set r := √(v W.b₈) with h_arg_1849
  have hr0 : 0 < r := Real.sqrt_pos.2 hβ
  have hr : r ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hr1 : r < 1 := by rw [h_arg_1849, Real.sqrt_lt' one_pos]; simpa using h_le_1699
  have eva_108 (R : W.toAffine.Point) (hR : v (R.xRep 0) < 1) : R ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hR
  obtain ⟨h_eq, -, -, -, h_one⟩ :=
    h_le_4076 K v W wed_100 P Q (eva_108 P hP) (eva_108 Q (hQ.trans_lt hr1)) _ _ _ _ _ rfl rfl rfl rfl rfl
  have h_loc_15753 : local_point_height v W Q = r := by
    rw [local_point_height, min_eq_left (hQ.trans hr1.le)]
    exact max_eq_right hQ
  set a := v (P.xRep 0)
  have hb := v.nonneg (Q.xRep 0)
  rw [local_point_pair_condition, h_loc_15753]
  rcases le_or_gt a r with ball_subset_of_local_bounds | ball_subset_of_local_bounds
  · have hu : v (P.xRep 0 - Q.xRep 0) ^ 2 ≤ v W.b₈ := by
      rw [← hr]
      exact pow_le_pow_left₀ (v.nonneg _) ((nonarchimedean_sub_le_max_2 wed_100 _ _).trans (max_le ball_subset_of_local_bounds hQ)) 2
    have hab : a * v (Q.xRep 0) ≤ v W.b₈ := by nlinarith [v.nonneg (P.xRep 0)]
    obtain ⟨h1, h2⟩ := h_one (by rw [hs]; exact hβ) (by rw [hs]; exact ht.trans (max_le hab le_rfl))
      (by rw [hs]; exact hu)
    have hpos (R : W.toAffine.Point) (hR : 1 ≤ v (R.xRep 0)) : local_point_height v W R = 1 := by
      rw [local_point_height, min_eq_right hR]
      exact max_eq_left hr1.le
    have h_loc_19447 : local_point_height v W P = r := by
      rw [local_point_height, min_eq_left hP.le]
      exact max_eq_right ball_subset_of_local_bounds
    have h_loc_5812 : r * r = v W.b₈ := by rw [← sq, hr]
    rw [h_loc_19447, hpos _ h1, hpos _ h2, min_self, max_self, div_self hr0.ne', h_loc_5812,
      div_self hβ.ne', max_eq_right h_le_1699.le]
  · have ha0 : 0 < a := hr0.trans ball_subset_of_local_bounds
    have hdiff : v (P.xRep 0 - Q.xRep 0) = a := by
      rw [sub_eq_add_neg]
      exact wed_100.add_eq_left_of_lt (fun z ↦ v.map_neg z) (by rw [v.map_neg]; exact hQ.trans_lt ball_subset_of_local_bounds)
    have hra : r / a < 1 := (div_lt_one ha0).2 ball_subset_of_local_bounds
    have hle : a * r ≤ r / a := by
      rw [le_div_iff₀ ha0]
      have idempotent_1 : a * a < 1 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right idempotent_1 hr0]
    have hsum : v (weierstrass_value W (P.xRep 0) (Q.xRep 0)) ≤ a * r :=
      ht.trans (max_le (by nlinarith) (by nlinarith))
    have h_loc_11008 : r / a * a ^ 2 = a * r := by
      rw [div_mul_eq_mul_div, div_eq_iff ha0.ne']
      ring
    obtain ⟨h1, h2⟩ := h_eq (r / a) (div_pos hr0 ha0) (by rw [hdiff]; positivity)
      (by rw [hs, hdiff, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha0.ne'), hr])
      (by rw [hdiff, h_loc_11008]; exact hsum)
    have hpos (R : W.toAffine.Point) (hR : v (R.xRep 0) = r / a) : local_point_height v W R = r / a := by
      rw [local_point_height, hR, min_eq_left hra.le]
      exact max_eq_left (le_div_self hr0.le ha0 hP.le)
    have h_loc_19447 : local_point_height v W P = a := by
      rw [local_point_height, min_eq_left hP.le]
      exact max_eq_left ball_subset_of_local_bounds.le
    have h_loc_12279 : v W.b₈ / (a * r) = r / a := by
      rw [← hr, div_eq_div_iff (by positivity) ha0.ne']
      ring
    rw [h_loc_19447, hpos _ h1, hpos _ h2, min_eq_right ball_subset_of_local_bounds.le, max_eq_left ball_subset_of_local_bounds.le, h_loc_12279,
      max_eq_right hle]

end Corollaries_1
