module

public import P.WeierstrassLogBoundOfEstimates_M77467

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

private def weierstrass_coordinate_map_1 (x : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)

private def weierstrass_pair_value (x y : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma variable_change_eval (x y : F) :
    (C • W).toAffine.polynomial.evalEval (weierstrass_coordinate_map_1 C x) (weierstrass_pair_value C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, weierstrass_coordinate_map_1, weierstrass_pair_value]
  ring

private lemma variable_change_eval_x (x y : F) :
    (C • W).toAffine.polynomialX.evalEval (weierstrass_coordinate_map_1 C x) (weierstrass_pair_value C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 4 * (W.toAffine.polynomialX.evalEval x y +
        C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄,
    weierstrass_coordinate_map_1, weierstrass_pair_value]
  ring

private lemma variable_change_eval_y (x y : F) :
    (C • W).toAffine.polynomialY.evalEval (weierstrass_coordinate_map_1 C x) (weierstrass_pair_value C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₃, weierstrass_coordinate_map_1, weierstrass_pair_value]
  ring

private lemma variable_change_equation_iff (x y : F) :
    (C • W).toAffine.Equation (weierstrass_coordinate_map_1 C x) (weierstrass_pair_value C x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, variable_change_eval, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

private lemma nonsingular_change_iff (x y : F) :
    (C • W).toAffine.Nonsingular (weierstrass_coordinate_map_1 C x) (weierstrass_pair_value C x y) ↔
      W.toAffine.Nonsingular x y := by
  have wed_100 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [Affine.Nonsingular, Affine.Nonsingular, variable_change_equation_iff,
    variable_change_eval_x, variable_change_eval_y]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    rcases h with h | h <;> apply h <;> simp [hc.1, hc.2]
  · by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
    · left
      rw [hY, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ wed_100) (h.resolve_right (not_not.mpr hY))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ wed_100) hY)

private lemma weierstrass_coordinate_map_injective {x₁ x₂ : F}
    (h : weierstrass_coordinate_map_1 C x₁ = weierstrass_coordinate_map_1 C x₂) : x₁ = x₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma pair_value_injective_right {x y₁ y₂ : F}
    (h : weierstrass_pair_value C x y₁ = weierstrass_pair_value C x y₂) : y₁ = y₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma neg_weierstrass_pair (x y : F) :
    (C • W).toAffine.negY (weierstrass_coordinate_map_1 C x) (weierstrass_pair_value C x y) =
      weierstrass_pair_value C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, weierstrass_coordinate_map_1, weierstrass_pair_value]
  ring

private lemma variable_change_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (weierstrass_coordinate_map_1 C x₁) (weierstrass_coordinate_map_1 C x₂)
        (weierstrass_pair_value C x₁ y₁) (weierstrass_pair_value C x₂ y₂) =
      ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have wed_100 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : weierstrass_pair_value C x₁ y₁ ≠
        (C • W).toAffine.negY (weierstrass_coordinate_map_1 C x₁) (weierstrass_pair_value C x₁ y₁) := by
      rw [neg_weierstrass_pair]
      exact fun h ↦ hy (pair_value_injective_right C h)
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, neg_weierstrass_pair]
    have hden : weierstrass_pair_value C x₁ y₁ - weierstrass_pair_value C x₁ (W.toAffine.negY x₁ y₁) =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      simp only [weierstrass_pair_value]
      ring
    have hnum : 3 * weierstrass_coordinate_map_1 C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * weierstrass_coordinate_map_1 C x₁ +
        (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * weierstrass_pair_value C x₁ y₁ =
        ((C.u⁻¹ : Fˣ) : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        weierstrass_coordinate_map_1, weierstrass_pair_value]
      ring
    rw [hden, hnum]
    field_simp
  · have hx' : weierstrass_coordinate_map_1 C x₁ ≠ weierstrass_coordinate_map_1 C x₂ :=
      fun h ↦ hx (weierstrass_coordinate_map_injective C h)
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hden : weierstrass_coordinate_map_1 C x₁ - weierstrass_coordinate_map_1 C x₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) := by
      simp only [weierstrass_coordinate_map_1]
      ring
    have hnum : weierstrass_pair_value C x₁ y₁ - weierstrass_pair_value C x₂ y₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - y₂ - C.s * (x₁ - x₂)) := by
      simp only [weierstrass_pair_value]
      ring
    rw [hden, hnum]
    field_simp

private lemma variable_change_add_x (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX (weierstrass_coordinate_map_1 C x₁) (weierstrass_coordinate_map_1 C x₂)
        (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      weierstrass_coordinate_map_1 C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, weierstrass_coordinate_map_1]
  ring

private lemma variable_change_add_y (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY (weierstrass_coordinate_map_1 C x₁) (weierstrass_coordinate_map_1 C x₂)
        (weierstrass_pair_value C x₁ y₁) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      weierstrass_pair_value C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, weierstrass_coordinate_map_1, weierstrass_pair_value]
  ring

private def affine_point_change_of_variables : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((nonsingular_change_iff W C x y).mpr h)

private lemma map_affine_point_add_1 [DecidableEq F] (P Q : W.toAffine.Point) :
    affine_point_change_of_variables W C (P + Q) = affine_point_change_of_variables W C P + affine_point_change_of_variables W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · show affine_point_change_of_variables W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (weierstrass_coordinate_map_1 C) hxy.1) ?_).symm
    rw [neg_weierstrass_pair, hxy.2, hxy.1]
  · have hxy' : ¬(weierstrass_coordinate_map_1 C x₁ = weierstrass_coordinate_map_1 C x₂ ∧ weierstrass_pair_value C x₁ y₁ =
        (C • W).toAffine.negY (weierstrass_coordinate_map_1 C x₂) (weierstrass_pair_value C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := weierstrass_coordinate_map_injective C hx
      rw [neg_weierstrass_pair] at hy
      exact hxy ⟨rfl, pair_value_injective_right C hy⟩
    show affine_point_change_of_variables W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, variable_change_slope W C h₁.1 h₂.1 hxy, variable_change_add_x,
      variable_change_add_y]
    exact ⟨rfl, rfl⟩

private def change_variables_hom [DecidableEq F] :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := affine_point_change_of_variables W C
  map_zero' := rfl
  map_add' := map_affine_point_add_1 W C

private lemma map_affine_point_injective :
    Function.Injective (affine_point_change_of_variables W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Affine.Point.some_ne_zero _)
  · exact absurd h (Affine.Point.some_ne_zero _)
  · have h' : Affine.Point.some _ _ _ = Affine.Point.some _ _ _ := h
    rw [Affine.Point.some.injEq] at h'
    obtain rfl := weierstrass_coordinate_map_injective C h'.1
    obtain rfl := pair_value_injective_right C h'.2
    rfl

private lemma map_affine_point_surjective :
    Function.Surjective (affine_point_change_of_variables W C) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨.zero, rfl⟩
  have hvu : ((C.u⁻¹ : Fˣ) : F) * C.u = 1 := Units.inv_mul C.u
  have hX : weierstrass_coordinate_map_1 C ((C.u : F) ^ 2 * x' + C.r) = x' := by
    simp only [weierstrass_coordinate_map_1]
    linear_combination (((C.u⁻¹ : Fˣ) : F) * C.u + 1) * x' * hvu
  have hY : weierstrass_pair_value C ((C.u : F) ^ 2 * x' + C.r)
      ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) = y' := by
    simp only [weierstrass_pair_value]
    linear_combination (((C.u⁻¹ : Fˣ) : F) ^ 2 * (C.u : F) ^ 2 +
      ((C.u⁻¹ : Fˣ) : F) * C.u + 1) * y' * hvu
  refine ⟨.some _ _ ((nonsingular_change_iff W C _ _).mp (by rw [hX, hY]; exact h')), ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩

theorem weierstrass_estimate_1 : weierstrass_variable_change_affine_x := by
  intro W C
  refine ⟨AddEquiv.ofBijective (change_variables_hom W C)
    ⟨map_affine_point_injective W C, map_affine_point_surjective W C⟩,
    ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2, -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r),
    pow_ne_zero _ (Units.ne_zero _), fun x y h ↦ ?_⟩
  have hx : weierstrass_coordinate_map_1 C x =
      ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * x + -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r) := by
    simp only [weierstrass_coordinate_map_1]
    ring
  refine ⟨weierstrass_pair_value C x y, hx ▸ (nonsingular_change_iff W C x y).mpr h, ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hx, rfl⟩

end Corollaries_1
