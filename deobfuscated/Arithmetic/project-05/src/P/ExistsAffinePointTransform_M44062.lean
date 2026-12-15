module
public import P.PrimeTorsionCondition_M61903

@[expose] public section

namespace Corollaries_1

open Filter Topology WeierstrassCurve

private theorem exists_affine_point_transform (hA : rat_affine_log_height_difference_bound)
    {W W' : WeierstrassCurve ℚ}
    (e : W.toAffine.Point ≃+ W'.toAffine.Point) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : W'.toAffine.Nonsingular (a * x + b) y'), e (.some x y h) = .some (a * x + b) y' h') :
    ∃ C : ℝ, ∀ Q : W.toAffine.Point, |(e Q).naiveHeight - Q.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := hA a b ha
  refine ⟨C, fun Q ↦ ?_⟩
  match Q with
  | 0 =>
    have h0 : ∀ V : WeierstrassCurve ℚ, (0 : V.toAffine.Point).naiveHeight = 0 := fun V ↦ by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
      simp
    rw [map_zero, h0, h0, sub_self, abs_zero]
    exact (abs_nonneg _).trans (hC 0)
  | .some x y h =>
    obtain ⟨y', h', hxy⟩ := he x y h
    rw [hxy, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    simpa using hC x

private theorem transfer_weierstrass_height (hL : weierstrass_polynomial_condition) (hA : rat_affine_log_height_difference_bound)
    {W : WeierstrassCurve ℚ} {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0)
    (e : W.toAffine.Point ≃+ weierstrass_model A B) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : (curve_of_invariants A B).toAffine.Nonsingular (a * x + b) y'),
      e (.some x y h) = .some (a * x + b) y' h') (P : W.toAffine.Point) :
    affine_point_height P = binary_map_height (e P) := by
  obtain ⟨C, hC⟩ := exists_affine_point_transform hA e ha he
  have hlim := hL A B hD (e P)
  have hdiff : Tendsto (fun m : ℕ ↦ ((2 ^ m) • e P).naiveHeight / 4 ^ m -
      ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 0) := by
    have h_loc_24468 : Tendsto (fun m : ℕ ↦ C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine squeeze_zero_norm (fun m ↦ ?_) h_loc_24468
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    gcongr
    have h := hC ((2 ^ m) • P)
    rwa [map_nsmul] at h
  have hP : Tendsto (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (𝓝 (binary_map_height (e P))) := by
    simpa using hlim.sub hdiff
  exact hP.limUnder_eq

private theorem log_invariant_le_height {A B : ℤ} (hD : weierstrass_invariant A B ≠ 0) :
    Real.log |(weierstrass_invariant A B : ℝ)| ≤ Real.log 31 + weierstrass_height_1 A B := by
  have hpos : (0 : ℝ) < |(weierstrass_invariant A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  set M : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have first_period_eq : (0 : ℝ) < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h1 : (|A| : ℝ) ^ 3 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hbound : |(weierstrass_invariant A B : ℝ)| ≤ 31 * M := by
    simp only [weierstrass_invariant, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num [Int.cast_abs]
      _ ≤ 31 * M := by linarith
  calc Real.log |(weierstrass_invariant A B : ℝ)| ≤ Real.log (31 * M) := Real.log_le_log hpos hbound
    _ = Real.log 31 + weierstrass_height_1 A B := by
        rw [Real.log_mul (by norm_num) first_period_eq.ne']
        rfl

private theorem log_two_le_weierstrass_height (A B : ℤ) : Real.log 2 ≤ weierstrass_height_1 A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

private theorem log_sum_le_multiple_log_two : Real.log 31 + 12 * Real.log 36 ≤ 77 * Real.log 2 := by
  have h31 : Real.log 31 ≤ 5 * Real.log 2 := by
    calc Real.log 31 ≤ Real.log (2 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have h_loc_21707 : Real.log 36 ≤ 6 * Real.log 2 := by
    calc Real.log 36 ≤ Real.log (2 ^ 6) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 6 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith

theorem weierstrass_log_estimate_1 : weierstrass_prime_bound_8 := by
  intro c h_arg_9440 h_loc_18763 h_loc_13888 h_loc_19655
  obtain ⟨hc, hLc⟩ := h_arg_9440
  have h_loc_20323 : (0 : ℝ) < c / 78 := div_pos hc (by norm_num)
  refine ⟨h_loc_20323, fun W hΔ stable_subspace_of_commuting_span P hP ↦ ?_⟩
  obtain ⟨A, B, hdisc, h_loc_10644, h_arg_9791, e, a, b, ha, he⟩ := h_loc_18763 W hΔ stable_subspace_of_commuting_span
  rw [transfer_weierstrass_height h_loc_13888.1 h_loc_19655 hdisc e ha he P]
  have hnt : ¬ IsOfFinAddOrder (e P) := by
    intro h
    apply hP
    simpa using e.symm.toAddMonoidHom.isOfFinAddOrder h
  have hei_109 := hLc A B hdisc h_loc_10644 (e P) hnt
  have h_le_4522 : Real.log |(W.Δ : ℝ)| ≤ 78 * weierstrass_height_1 A B := by
    have h1 := log_invariant_le_height hdisc
    have h2 := log_two_le_weierstrass_height A B
    have h3 := log_sum_le_multiple_log_two
    linarith
  calc c / 78 * Real.log |(W.Δ : ℝ)| ≤ c / 78 * (78 * weierstrass_height_1 A B) :=
        mul_le_mul_of_nonneg_left h_le_4522 h_loc_20323.le
    _ = c * weierstrass_height_1 A B := by ring
    _ ≤ binary_map_height (e P) := hei_109

end Corollaries_1
