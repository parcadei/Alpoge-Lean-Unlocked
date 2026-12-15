module

public import P.SomeMemNonsingularPointsIff_M46548

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma padic_norm_le_of_dvd_2 {a b : ℤ_[p]} (h : b ∣ a) : ‖a‖ ≤ ‖b‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

private lemma local_curve_condition_padic (hW : padic_curve_condition_1 W) :
    absolute_value_weierstrass_curve_condition (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) := by
  obtain ⟨h₂, h₄, h₆, hp, h₈⟩ := hW
  simp only [absolute_value_weierstrass_curve_condition, baseChange, map_b₂, map_b₄, map_b₆, map_b₈]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (PadicInt.isUnit_iff.mp h₂ :)
  · exact padic_norm_le_of_dvd_2 h₄
  · exact padic_norm_le_of_dvd_2 h₆
  · exact (PadicInt.norm_lt_one_iff_dvd _).mpr hp
  · exact fun h => h₈ (PadicInt.coe_eq_zero.mp h)

private lemma local_height_add_or_sub_eq_one (R : (W.baseChange ℚ_[p]).toAffine.Point) :
    local_point_height (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R =
      max (min ‖R.xRep 0‖ 1) √‖W.b₈‖ := by
  simp [local_point_height, baseChange, map_b₈]

private lemma nonsingular_of_local_height_one (h_loc_13305 : curve_prime_reduction_condition)
    (hW : padic_curve_condition_1 W) {R : (W.baseChange ℚ_[p]).toAffine.Point}
    (hR : local_point_height (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R = 1) :
    R ∈ nonsingularPoints_1 W := by
  rcases R with _ | ⟨x, y, h⟩
  · exact zero_mem_nonsingular_points W
  rw [some_mem_nonsingular_points_iff W h]
  intro hxy
  have hx := h_loc_13305 p W x y hW h.1 hxy
  have hb : √‖W.b₈‖ < 1 :=
    (Real.sqrt_lt' one_pos).mpr <|
      by simpa using (PadicInt.norm_lt_one_iff_dvd _).mpr hW.2.2.2.1
  rw [local_height_add_or_sub_eq_one] at hR
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hR
  exact (max_lt ((min_le_left _ _).trans_lt hx) hb).ne hR

open Classical in
theorem padic_absolute_value_condition : padic_local_curve_condition := by
  intro h_loc_11455 h_loc_13305 p _ W P Q hW
  set v := NormedField.toAbsoluteValue ℚ_[p]
  have wed_100 : IsNonarchimedean v := IsUltrametricDist.norm_add_le_max
  have hl := h_loc_11455 ℚ_[p] v _ wed_100 (local_curve_condition_padic hW) P Q _ _ rfl rfl
  have h₈ : 0 < ‖W.b₈‖ := norm_pos_iff.mpr hW.2.2.2.2
  have hr : 0 < √‖W.b₈‖ := Real.sqrt_pos.mpr h₈
  have hpos (R : (W.baseChange ℚ_[p]).toAffine.Point) : 0 < local_point_height v _ R :=
    hr.trans_le ((le_max_right _ _).trans_eq (local_height_add_or_sub_eq_one R).symm)
  have combine_arithmetic_bounds (R : (W.baseChange ℚ_[p]).toAffine.Point) (hR : ‖R.xRep 0‖ ^ 2 ≤ ‖W.b₈‖) :
      local_point_height v _ R = √‖W.b₈‖ := by
    rw [local_height_add_or_sub_eq_one]
    exact max_eq_right ((min_le_left _ _).trans (Real.le_sqrt_of_sq_le hR))
  refine ⟨fun hPQ => ?_, fun hP hQ => ?_⟩
  · have hst : local_point_height v _ P = local_point_height v _ Q := by
      rw [local_height_add_or_sub_eq_one, local_height_add_or_sub_eq_one, hPQ]
    have h1 : (1 : ℝ) ∈ ({local_point_height v _ (P + Q), local_point_height v _ (P - Q)} : Multiset ℝ) := by
      rw [hl, hst, min_self, max_self, div_self (hpos Q).ne']
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact .inr (nonsingular_of_local_height_one h_loc_13305 hW h1.symm)
    · exact .inl (nonsingular_of_local_height_one h_loc_13305 hW h1.symm)
  · have hb : v (W.baseChange ℚ_[p]).b₈ = ‖W.b₈‖ := by simp [v, baseChange, map_b₈]
    rw [combine_arithmetic_bounds P hP, combine_arithmetic_bounds Q hQ, hb, min_self, max_self, div_self hr.ne', Real.mul_self_sqrt h₈.le,
      div_self h₈.ne', max_eq_right (PadicInt.norm_le_one _)] at hl
    have h1 : local_point_height v _ (P - Q) ∈ ({1, 1} : Multiset  ℝ) := by
      rw [← hl]
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at h1
    exact nonsingular_of_local_height_one h_loc_13305 hW                            h1

end Corollaries_1
