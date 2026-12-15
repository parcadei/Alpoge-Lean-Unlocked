module
public import P.BoundedAdjointLattice_M95141

namespace Corollaries_1

open WeierstrassCurve Filter Topology Real

section Substitution

variable (W : WeierstrassCurve ℚ) (v : ℚ)

private def rational_weierstrass_curve_1 : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -27 * W.c₄ / v ^ 4, -54 * W.c₆ / v ^ 6⟩

private def weierstrass_parameter (x : ℚ) : ℚ := (36 * x + 3 * W.b₂) / v ^ 2

private def weierstrass_rational_expression (x y : ℚ) : ℚ := 108 * (2 * y + W.a₁ * x + W.a₃) / v ^ 3

variable {W v}

private lemma eq_zero_iff_of_nonzero_factor {c a b : ℚ} (hc : c ≠ 0) (h : a = c * b) : a = 0 ↔ b = 0 := by
  rw [h, mul_eq_zero, or_iff_right hc]

private lemma transformed_affine_equation_iff (wed_100 : v ≠ 0) (x y : ℚ) :
    (rational_weierstrass_curve_1 W v).toAffine.Equation (weierstrass_parameter W v x) (weierstrass_rational_expression W v x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  refine eq_zero_iff_of_nonzero_factor (c := 46656 / v ^ 6) (by positivity) ?_
  simp only [rational_weierstrass_curve_1, weierstrass_parameter, weierstrass_rational_expression, c₄, c₆, b₂, b₄, b₆]
  field_simp
  ring

private lemma transformed_nonsingular_iff (wed_100 : v ≠ 0) (x y : ℚ) :
    (rational_weierstrass_curve_1 W v).toAffine.Nonsingular (weierstrass_parameter W v x) (weierstrass_rational_expression W v x y) ↔
      W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', transformed_affine_equation_iff wed_100]
  refine and_congr_right fun _ => ?_
  have hX : (rational_weierstrass_curve_1 W v).a₁ * weierstrass_rational_expression W v x y -
      (3 * weierstrass_parameter W v x ^ 2 + 2 * (rational_weierstrass_curve_1 W v).a₂ * weierstrass_parameter W v x +
        (rational_weierstrass_curve_1 W v).a₄) =
      648 / v ^ 4 * (2 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) -
        W.a₁ * (2 * y + W.a₁ * x + W.a₃)) := by
    simp only [rational_weierstrass_curve_1, weierstrass_parameter, weierstrass_rational_expression, c₄, b₂, b₄]
    field_simp
    ring
  have hY : 2 * weierstrass_rational_expression W v x y + (rational_weierstrass_curve_1 W v).a₁ * weierstrass_parameter W v x +
      (rational_weierstrass_curve_1 W v).a₃ = 216 / v ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by
    simp only [rational_weierstrass_curve_1, weierstrass_rational_expression]
    field_simp
    ring
  have h4 : (648 : ℚ) / v ^ 4 ≠ 0 := by positivity
  have h3 : (216 : ℚ) / v ^ 3 ≠ 0 := by positivity
  rw [hX, hY, ← not_iff_not, not_or, not_or, not_not, not_not, not_not, not_not,
    mul_eq_zero, mul_eq_zero, or_iff_right h4, or_iff_right h3]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1 / 2 + W.a₁ * h2 / 2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination 2 * h1 - W.a₁ * h2, h2⟩

private lemma weierstrass_parameter_sub (wed_100 : v ≠ 0) (x₁ x₂ : ℚ) :
    weierstrass_parameter W v x₁ - weierstrass_parameter W v x₂ = 36 / v ^ 2 * (x₁ - x₂) := by
  simp only [weierstrass_parameter]
  field_simp
  ring

private lemma weierstrass_parameter_injective (wed_100 : v ≠ 0) {x₁ x₂ : ℚ} :
    weierstrass_parameter W v x₁ = weierstrass_parameter W v x₂ ↔ x₁ = x₂ := by
  rw [← sub_eq_zero, weierstrass_parameter_sub wed_100, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

private lemma transformed_negation_difference (wed_100 : v ≠ 0) (x y₁ y₂ : ℚ) :
    weierstrass_rational_expression W v x y₁ -
        (rational_weierstrass_curve_1 W v).toAffine.negY (weierstrass_parameter W v x) (weierstrass_rational_expression W v x y₂) =
      216 / v ^ 3 * (y₁ - W.toAffine.negY x y₂) := by
  simp only [Affine.negY, rational_weierstrass_curve_1, weierstrass_rational_expression]
  field_simp
  ring

private lemma transformed_opposite_points_iff (wed_100 : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} :
    (weierstrass_parameter W v x₁ = weierstrass_parameter W v x₂ ∧ weierstrass_rational_expression W v x₁ y₁ =
        (rational_weierstrass_curve_1 W v).toAffine.negY (weierstrass_parameter W v x₂) (weierstrass_rational_expression W v x₂ y₂)) ↔
      (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
  rw [weierstrass_parameter_injective wed_100]
  refine ⟨fun ⟨hx, hy⟩ => ⟨hx, ?_⟩, fun ⟨hx, hy⟩ => ⟨hx, ?_⟩⟩ <;> subst hx
  · rwa [← sub_eq_zero, transformed_negation_difference wed_100, mul_eq_zero, or_iff_right (by positivity),
      sub_eq_zero] at hy
  · rw [← sub_eq_zero, transformed_negation_difference wed_100, hy, sub_self, mul_zero]

private lemma transformed_affine_slope (wed_100 : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (rational_weierstrass_curve_1 W v).toAffine.slope (weierstrass_parameter W v x₁) (weierstrass_parameter W v x₂)
        (weierstrass_rational_expression W v x₁ y₁) (weierstrass_rational_expression W v x₂ y₂) =
      3 * (2 * W.toAffine.slope x₁ x₂ y₁ y₂ + W.a₁) / v := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy' : weierstrass_rational_expression W v x₁ y₁ ≠
        (rational_weierstrass_curve_1 W v).toAffine.negY (weierstrass_parameter W v x₂) (weierstrass_rational_expression W v x₂ y₂) :=
      fun h => hxy ((transformed_opposite_points_iff wed_100).1 ⟨(weierstrass_parameter_injective wed_100).2 hx, h⟩)
    have h_loc_7969 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx h_loc_7969
    have hD : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
    have e1 : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
      simp only [Affine.negY]
      ring
    have e2 : weierstrass_rational_expression W v x₁ y₁ -
        (rational_weierstrass_curve_1 W v).toAffine.negY (weierstrass_parameter W v x₁) (weierstrass_rational_expression W v x₁ y₁) =
        216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
      rw [transformed_negation_difference wed_100, e1]
    rw [e1, e2]
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) /
        (2 * y₁ + W.a₁ * x₁ + W.a₃) = ℓ := ⟨_, rfl⟩
    have h_le_4752 := (div_eq_iff hD).1 hℓ
    have hden : 216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) ≠ 0 := mul_ne_zero (by positivity) hD
    rw [hℓ, div_eq_iff hden]
    simp only [rational_weierstrass_curve_1, weierstrass_parameter, c₄, b₂, b₄]
    linear_combination (1296 / v ^ 4) * h_le_4752
  · have hx' : weierstrass_parameter W v x₁ ≠ weierstrass_parameter W v x₂ :=
      fun h => hx ((weierstrass_parameter_injective wed_100).1 h)
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx']
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [weierstrass_parameter_sub wed_100]
    simp only [weierstrass_rational_expression]
    field_simp
    ring

private lemma transformed_add_x (wed_100 : v ≠ 0) (x₁ x₂ ℓ : ℚ) :
    (rational_weierstrass_curve_1 W v).toAffine.addX (weierstrass_parameter W v x₁) (weierstrass_parameter W v x₂)
        (3 * (2 * ℓ + W.a₁) / v) = weierstrass_parameter W v (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, rational_weierstrass_curve_1, weierstrass_parameter, b₂]
  field_simp
  ring

private lemma transformed_add_y (wed_100 : v ≠ 0) (x₁ x₂ y₁ ℓ : ℚ) :
    (rational_weierstrass_curve_1 W v).toAffine.addY (weierstrass_parameter W v x₁) (weierstrass_parameter W v x₂)
        (weierstrass_rational_expression W v x₁ y₁) (3 * (2 * ℓ + W.a₁) / v) =
      weierstrass_rational_expression W v (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, rational_weierstrass_curve_1,
    weierstrass_parameter, weierstrass_rational_expression, b₂]
  field_simp
  ring

private noncomputable def transformed_affine_point (wed_100 : v ≠ 0) :
    W.toAffine.Point → (rational_weierstrass_curve_1 W v).toAffine.Point
  | .zero => .zero
  | .some x y h =>
    .some (weierstrass_parameter W v x) (weierstrass_rational_expression W v x y) ((transformed_nonsingular_iff wed_100 x y).2 h)

private noncomputable def rational_curve_point_hom (wed_100 : v ≠ 0) :
    W.toAffine.Point →+ (rational_weierstrass_curve_1 W v).toAffine.Point where
  toFun := transformed_affine_point wed_100
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · have h' := (transformed_opposite_points_iff wed_100).2 hxy
      rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      exact (Affine.Point.add_of_Y_eq h'.1 h'.2).symm
    · have h' := fun h => hxy ((transformed_opposite_points_iff (v := v) wed_100).1 h)
      rw [Affine.Point.add_some hxy]
      simp only [transformed_affine_point]
      rw [Affine.Point.add_some h', Affine.Point.some.injEq, transformed_affine_slope wed_100 h₁.1 h₂.1 hxy,
        transformed_add_x wed_100, transformed_add_y wed_100]
      exact ⟨rfl, rfl⟩

private lemma change_affine_point (wed_100 : v ≠ 0) {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    rational_curve_point_hom wed_100 (.some x y h) =
      .some (weierstrass_parameter W v x) (weierstrass_rational_expression W v x y) ((transformed_nonsingular_iff wed_100 x y).2 h) :=
  rfl

private lemma curve_point_map_bijective (wed_100 : v ≠ 0) : Function.Bijective (rational_curve_point_hom (W := W) wed_100) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · exact absurd h (by rw [change_affine_point]; exact fun h => nomatch h)
    · exact absurd h (by rw [change_affine_point]; exact fun h => nomatch h)
    · rw [change_affine_point, change_affine_point, Affine.Point.some.injEq] at h
      obtain ⟨hx, hy⟩ := h
      obtain rfl := (weierstrass_parameter_injective wed_100).1 hx
      have hy' : y₁ = y₂ := by
        simp only [weierstrass_rational_expression] at hy
        field_simp at hy
        linarith
      subst hy'
      rfl
  · rintro (_ | ⟨x', y', h'⟩)
    · exact ⟨.zero, rfl⟩
    · obtain ⟨x, rfl⟩ : ∃ x, weierstrass_parameter W v x = x' :=
        ⟨(v ^ 2 * x' - 3 * W.b₂) / 36, by simp only [weierstrass_parameter]; field_simp; ring⟩
      obtain ⟨y, rfl⟩ : ∃ y, weierstrass_rational_expression W v x y = y' :=
        ⟨(v ^ 3 * y' / 108 - W.a₁ * x - W.a₃) / 2, by simp only [weierstrass_rational_expression]; field_simp; ring⟩
      exact ⟨.some x y ((transformed_nonsingular_iff wed_100 x y).1 h'), rfl⟩

end Substitution

section number_field_zeta_condition

open Height

private lemma log_height_affine_le (a b x : ℚ) :
    logHeight₁ (a * x + b) ≤
      logHeight₁ x + (totalWeight ℚ * Real.log 2 + logHeight₁ a + logHeight₁ b) := by
  have h1 := logHeight₁_add_le (a * x) b
  have h2 := logHeight₁_mul_le a x
  linarith

variable {W : WeierstrassCurve ℚ} {v : ℚ}

private lemma point_map_naive_height_difference_bound (wed_100 : v ≠ 0) :
    ∃ K : ℝ, ∀ P : W.toAffine.Point, |(rational_curve_point_hom wed_100 P).naiveHeight - P.naiveHeight| ≤ K := by
  set K₁ := totalWeight ℚ * Real.log 2 + logHeight₁ (36 / v ^ 2) + logHeight₁ (3 * W.b₂ / v ^ 2)
  set K₂ := totalWeight ℚ * Real.log 2 + logHeight₁ (v ^ 2 / 36) + logHeight₁ (-W.b₂ / 12)
  have hK₂ : 0 ≤ K₂ := by
    have := zero_le_logHeight₁ (v ^ 2 / 36)
    have := zero_le_logHeight₁ (-W.b₂ / 12)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (totalWeight ℚ)) (Real.log_pos
      (by norm_num : (1 : ℝ) < 2)).le
    linarith
  refine ⟨max K₁ K₂, ?_⟩
  rintro (_ | ⟨x, y, h⟩)
  · change |(0 : (rational_weierstrass_curve_1 W v).toAffine.Point).naiveHeight -
      (0 : W.toAffine.Point).naiveHeight| ≤ _
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    simpa using le_max_of_le_right hK₂
  · rw [change_affine_point, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Affine.Point.xRep_some]
    simp only [Matrix.cons_val_zero]
    have e1 : weierstrass_parameter W v x = 36 / v ^ 2 * x + 3 * W.b₂ / v ^ 2 := by
      simp only [weierstrass_parameter]
      ring
    have e2 : x = v ^ 2 / 36 * weierstrass_parameter W v x + -W.b₂ / 12 := by
      simp only [weierstrass_parameter]
      field_simp
      ring
    have h1 := log_height_affine_le (36 / v ^ 2) (3 * W.b₂ / v ^ 2) x
    have h2 := log_height_affine_le (v ^ 2 / 36) (-W.b₂ / 12) (weierstrass_parameter W v x)
    rw [← e1] at h1
    rw [← e2] at h2
    rw [abs_sub_le_iff]
    constructor
    · linarith [le_max_left K₁ K₂]
    · linarith [le_max_right K₁ K₂]

private lemma exists_add_equiv_bounded_height_difference (wed_100 : v ≠ 0) (W' : WeierstrassCurve ℚ)
    (hW' : W' = rational_weierstrass_curve_1 W v) :
    ∃ (e : W.toAffine.Point ≃+ W'.toAffine.Point) (K : ℝ),
      ∀ P, |(e P).naiveHeight - P.naiveHeight| ≤ K := by
  subst hW'
  obtain ⟨K, hK⟩ := point_map_naive_height_difference_bound (W := W) wed_100
  exact ⟨AddEquiv.ofBijective (rational_curve_point_hom wed_100) (curve_point_map_bijective wed_100), K, hK⟩

end number_field_zeta_condition

private lemma tendsto_div_four_pow_of_bounded_difference {f g : ℕ → ℝ} {K L : ℝ} (hK : ∀ m, |g m - f m| ≤ K)
    (hg : Tendsto (fun m => g m / 4 ^ m) atTop (𝓝 L)) :
    Tendsto (fun m => f m / 4 ^ m) atTop (𝓝 L) := by
  have h0 : Tendsto (fun m : ℕ => K / (4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hd : Tendsto (fun m => (g m - f m) / 4 ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) h0
    have h_le_8390 : (0 : ℝ) < 4 ^ m := pow_pos (by norm_num) m
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h_le_8390]
    exact div_le_div_of_nonneg_right (hK m) h_le_8390.le
  have := hg.sub hd
  simp only [sub_zero] at this
  refine this.congr fun m => ?_
  ring

private lemma invariant_scaling_factor_le_thirty_six (stable_subspace_of_commuting_span : finite_place_order_hypothesis) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hW : IsGloballyMinimal_1 W) (w : ℕ) (hw : 0 < w) (h4 : (w : ℤ) ^ 4 ∣ 27 * W.c₄)
    (abv_100 : (w : ℤ) ^ 6 ∣ 54 * W.c₆) : w ≤ 36 := by
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_left w 6
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right w 6
  have hg : 0 < Nat.gcd w 6 := Nat.gcd_pos_of_pos_right w (by norm_num : 0 < 6)
  have hcop : Nat.Coprime d k := by
    have := Nat.coprime_div_gcd_div_gcd (m := w) (n := 6) hg
    have e1 : w / Nat.gcd w 6 = d :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hd)
    have e2 : 6 / Nat.gcd w 6 = k :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hk)
    rwa [e1, e2] at this
  have has_matrix_derivative_at_ratio : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd
      omega
    · exact h
  have h_ne_zero_105 : ((Nat.gcd w 6 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hwz : (w : ℤ) = (Nat.gcd w 6 : ℤ) * d := by exact_mod_cast hd
  have h_loc_6365 : (6 : ℤ) = (Nat.gcd w 6 : ℤ) * k := by exact_mod_cast hk
  have hcz : IsCoprime (d : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have h_loc_19758 : (d : ℤ) ^ 4 ∣ W.c₄ := by
    have : (w : ℤ) ^ 4 ∣ 6 ^ 4 * W.c₄ := h4.trans ⟨48, by ring⟩
    rw [hwz, h_loc_6365, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 4 h_ne_zero_105)).1 this)
  have h_loc_124 : (d : ℤ) ^ 6 ∣ W.c₆ := by
    have : (w : ℤ) ^ 6 ∣ 6 ^ 6 * W.c₆ := abv_100.trans ⟨864, by ring⟩
    rw [hwz, h_loc_6365, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 6 h_ne_zero_105)).1 this)
  have h_le_4223 : d ≤ 6 := stable_subspace_of_commuting_span W hΔ hW d has_matrix_derivative_at_ratio h_loc_19758 h_loc_124
  have h_le_3966 : Nat.gcd w 6 ≤ 6 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right w 6)
  rw [hd]
  calc Nat.gcd w 6 * d ≤ 6 * 6 := Nat.mul_le_mul h_le_3966 h_le_4223
    _ = 36 := by norm_num

private lemma exists_log_comparison_constant : ∃ c : ℝ, 0 < c ∧ ∀ X M : ℝ, 1 ≤ X → X ≤ 36 ^ 12 * M →
    c * Real.log X ≤ Real.log (max M 2) := by
  obtain ⟨N, h_loc_22791⟩ : ∃ N : ℝ, N = 36 ^ 12 := ⟨_, rfl⟩
  have hN : 2 ≤ N := by rw [h_loc_22791]; norm_num
  have h_le_5243 : 0 < Real.log N := Real.log_pos (by linarith)
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_7281 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  refine ⟨Real.log 2 / (2 * Real.log N), by positivity, fun X M hX h_loc_13758 => ?_⟩
  rw [← h_loc_22791] at h_loc_13758
  have hc : Real.log 2 / (2 * Real.log N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 2 * (2 * Real.log N) = Real.log N := by ring
    linarith
  have h_le_3053 : 0 ≤ Real.log X := Real.log_nonneg hX
  have h_loc_4803 : Real.log 2 ≤ Real.log (max M 2) := Real.log_le_log (by norm_num) (le_max_right _ _)
  rcases le_or_gt X (N ^ 2) with h_loc_18716 | h_loc_16619
  · have : Real.log X ≤ 2 * Real.log N := by
      calc Real.log X ≤ Real.log (N ^ 2) := Real.log_le_log (by linarith) h_loc_18716
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    calc Real.log 2 / (2 * Real.log N) * Real.log X
        ≤ Real.log 2 / (2 * Real.log N) * (2 * Real.log N) := by gcongr
      _ = Real.log 2 := by field_simp
      _ ≤ _ := h_loc_4803
  · have h_le_1119 : 0 < N := by linarith
    have hM : X / N ≤ M := by   rw [div_le_iff₀ h_le_1119]; linarith
    have h_le_5481 : 0 < X / N := by positivity
    have h1 : Real.log X - Real.log N ≤ Real.log (max M 2) := by
      rw [← Real.log_div (by linarith) h_le_1119.ne']
      exact Real.log_le_log h_le_5481 (hM.trans (le_max_left _ _))
    have h2 : 2 * Real.log N <  Real.log X := by
      calc 2 * Real.log N = Real.log (N ^ 2) := by rw [Real.log_pow]; push_cast; ring
        _ < Real.log X := Real.log_lt_log (by positivity) h_loc_16619
    calc Real.log 2 / (2 * Real.log N) * Real.log X ≤ 1 / 2 * Real.log X := by gcongr
      _ ≤ _ := by linarith

public theorem lseries_condition_of_curve_matrix : curve_lseries_bound := by
  intro stable_subspace_of_commuting_span h_loc_23792
  obtain ⟨c, hc, hsize⟩ := exists_log_comparison_constant
  refine ⟨c, hc, fun W hΔ hW => ?_⟩
  have hbound := invariant_scaling_factor_le_thirty_six stable_subspace_of_commuting_span W hΔ hW
  have hP1 : ((1 : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ ((1 : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by simp
  obtain ⟨h_lt_332, h_loc_23024⟩ := Nat.findGreatest_spec
    (P := fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) (m := 1) (n := 36)
    (by norm_num) hP1
  set u := Nat.findGreatest
    (fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) 36 with h_arg_6372
  have hu1 : 1 ≤ u := Nat.le_findGreatest (by norm_num) hP1
  have h_loc_22846 : u ≤ 36 := Nat.findGreatest_le 36
  obtain ⟨a, ha⟩ := h_lt_332
  obtain ⟨b, hb⟩ := h_loc_23024
  have wed_100 : (u : ℚ) ≠ 0 := by
    have : (0 : ℚ) < u := by exact_mod_cast hu1
    exact this.ne'
  have haq : (27 : ℚ) * W.c₄ = (u : ℚ) ^ 4 * a := by exact_mod_cast ha
  have hbq : (54 : ℚ) * W.c₆ = (u : ℚ) ^ 6 * b := by exact_mod_cast hb
  have h_loc_11649 : curve_of_invariants (-a) (-b) = rational_weierstrass_curve_1 (W.baseChange ℚ) u := by
    ext
    · rfl
    · rfl
    · rfl
    · simp only [curve_of_invariants, rational_weierstrass_curve_1, WeierstrassCurve.baseChange, map_c₄,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination haq
    · simp only [curve_of_invariants, rational_weierstrass_curve_1, WeierstrassCurve.baseChange, map_c₆,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination hbq
  have hdisc : weierstrass_invariant (-a) (-b) ≠ 0 := by
    intro h
    apply hΔ
    have hrel := W.c_relation
    have e1 : ((u : ℤ) ^ 4 * a) ^ 3 = (27 * W.c₄) ^ 3 := by rw [ha]
    have e2 : ((u : ℤ) ^ 6 * b) ^ 2 = (54 * W.c₆) ^ 2 := by rw [hb]
    have key : weierstrass_invariant (-a) (-b) * (u : ℤ) ^ 12 = -78732 * (1728 * W.Δ) := by
      simp only [weierstrass_invariant]
      linear_combination -4 * e1 + 27 * e2 + 78732 * hrel
    rw [h, zero_mul] at key
    linarith
  have h_loc_10644 : szpiro_pair_condition (-a) (-b) := by
    intro p hp ⟨h_le_3848, h_le_2351⟩
    have h_loc_1618 : ((u * p : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ := by
      rw [ha]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 h_le_3848)
    have h_loc_24091 : ((u * p : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by
      rw [hb]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 h_le_2351)
    have height_linear_forms_le : u * p ≤ u :=
      Nat.le_findGreatest (hbound _ (Nat.mul_pos hu1 hp.pos) h_loc_1618 h_loc_24091) ⟨h_loc_1618, h_loc_24091⟩
    have hp1 : p ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using height_linear_forms_le) hu1
    have := hp.two_le
    omega
  have log_height_le_of_size_bound : c * log (complex_curve_height (W.map (Int.castRingHom ℂ))) ≤ weierstrass_height_1 (-a) (-b) := by
    have hX : complex_curve_height (W.map (Int.castRingHom ℂ)) =
        max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
      simp only [complex_curve_height, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
    rw [hX, weierstrass_height_1]
    apply hsize
    · by_cases h4 : W.c₄ = 0
      · have abv_100 : W.c₆ ≠ 0 := by
          intro abv_100
          apply hΔ
          have := W.c_relation
          rw [h4, abv_100] at this
          linarith
        have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs abv_100
        exact le_max_of_le_right (one_le_pow₀ this)
      · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
        exact le_max_of_le_left (one_le_pow₀ this)
    · have hu' : (u : ℝ) ≤ 36 := by exact_mod_cast h_loc_22846
      have h_loc_19033 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      have ball_subset_of_local_bounds : (27 : ℝ) * W.c₄ = (u : ℝ) ^ 4 * a := by exact_mod_cast ha
      have h_loc_19016 : (54 : ℝ) * W.c₆ = (u : ℝ) ^ 6 * b := by exact_mod_cast hb
      have complex_linear_part_basis := congrArg abs ball_subset_of_local_bounds
      have antilinear_part_eq := congrArg abs h_loc_19016
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 4)] at complex_linear_part_basis
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 54),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 6)] at antilinear_part_eq
      have fou_104 : |(W.c₄ : ℝ)| ≤ 36 ^ 4 * |(a : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_loc_19033 hu' 4) (abs_nonneg (a : ℝ))
        linarith [abs_nonneg (W.c₄ : ℝ)]
      have iterate_six_apply : |(W.c₆ : ℝ)| ≤ 36 ^ 6 * |(b : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_loc_19033 hu' 6) (abs_nonneg (b : ℝ))
        linarith [abs_nonneg (W.c₆ : ℝ)]
      have coordinate_ratio_bound : |(W.c₄ : ℝ)| ^ 3 ≤ 36 ^ 12 * |(a : ℝ)| ^ 3 := by
        calc |(W.c₄ : ℝ)| ^ 3 ≤ (36 ^ 4 * |(a : ℝ)|) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) fou_104 3
          _ = 36 ^ 12 * |(a : ℝ)| ^ 3 := by ring
      have h_loc_21479 : |(W.c₆ : ℝ)| ^ 2 ≤ 36 ^ 12 * (b : ℝ) ^ 2 := by
        calc |(W.c₆ : ℝ)| ^ 2 ≤ (36 ^ 6 * |(b : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) iterate_six_apply 2
          _ = 36 ^ 12 * (b : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
      push_cast
      rw [abs_neg, neg_sq]
      refine max_le (coordinate_ratio_bound.trans ?_) (h_loc_21479.trans ?_)
      · gcongr
        exact le_max_left _ _
      · gcongr
        exact le_max_right _ _
  obtain ⟨e, K, hK⟩ := exists_add_equiv_bounded_height_difference (W := W.baseChange ℚ) wed_100 (curve_of_invariants (-a) (-b)) h_loc_11649
  refine ⟨-a, -b, e, hdisc, h_loc_10644, log_height_le_of_size_bound, fun P => ?_⟩
  unfold point_height_1
  refine Tendsto.limUnder_eq (tendsto_div_four_pow_of_bounded_difference (f := fun m => ((2 ^ m) • P).naiveHeight)
    (g := fun m => ((2 ^ m) • e P).naiveHeight) (K := K) (fun m => ?_)
    (h_loc_23792 (-a) (-b) hdisc (e P)))
  rw [← map_nsmul]
  exact hK _

end Corollaries_1
