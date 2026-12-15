module
public import P.WeierstrassRepresentationSpace_M92196

public section

namespace Corollaries_1

open WeierstrassCurve Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (C : VariableChange K)

private def weierstrass_coordinate_3 (x : K) : K :=
  (C.u : K) ^ 2 * x + C.r

private def weierstrass_expression_1 (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

private lemma weierstrass_coordinate_eq_iff {x₁ x₂ : K} : weierstrass_coordinate_3 C x₁ = weierstrass_coordinate_3 C x₂ ↔ x₁ = x₂ := by
  simp [weierstrass_coordinate_3]

private lemma weierstrass_expression_eq_iff {x y₁ y₂ : K} : weierstrass_expression_1 C x y₁ = weierstrass_expression_1 C x y₂ ↔ y₁ = y₂ := by
  simp [weierstrass_expression_1]

private lemma equation_change_variables_iff (x y : K) :
    W.toAffine.Equation (weierstrass_coordinate_3 C x) (weierstrass_expression_1 C x y) ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  convert (mul_eq_zero_iff_left (pow_ne_zero 6 hu)) using 2
  simp only [weierstrass_coordinate_3, weierstrass_expression_1, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma nonsingular_variable_change_iff (x y : K) :
    W.toAffine.Nonsingular (weierstrass_coordinate_3 C x) (weierstrass_expression_1 C x y) ↔ (C • W).toAffine.Nonsingular x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hY : 2 * weierstrass_expression_1 C x y + W.a₁ * weierstrass_coordinate_3 C x + W.a₃ =
      (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [weierstrass_coordinate_3, weierstrass_expression_1, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hX : W.a₁ * weierstrass_expression_1 C x y - (3 * weierstrass_coordinate_3 C x ^ 2 + 2 * W.a₂ * weierstrass_coordinate_3 C x + W.a₄) =
      (C.u : K) ^ 4 * ((C • W).toAffine.a₁ * y -
        (3 * x ^ 2 + 2 * (C • W).toAffine.a₂ * x + (C • W).toAffine.a₄)) -
        C.s * (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [weierstrass_coordinate_3, weierstrass_expression_1, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [nonsingular_iff', nonsingular_iff', equation_change_variables_iff, hX, hY]
  refine and_congr_right' ?_
  simp only [ne_eq, ← not_and_or, not_iff_not]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hB := (mul_eq_zero.1 h₂).resolve_left (pow_ne_zero 3 hu)
    rw [hB, mul_zero, sub_zero] at h₁
    exact ⟨(mul_eq_zero.1 h₁).resolve_left (pow_ne_zero 4 hu), hB⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

private lemma neg_y_change_of_variables (x y : K) :
    W.toAffine.negY (weierstrass_coordinate_3 C x) (weierstrass_expression_1 C x y) = weierstrass_expression_1 C x ((C • W).toAffine.negY x y) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [negY, weierstrass_coordinate_3, weierstrass_expression_1, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma slope_change_variables [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (weierstrass_coordinate_3 C x₁) (weierstrass_coordinate_3 C x₂) (weierstrass_expression_1 C x₁ y₁) (weierstrass_expression_1 C x₂ y₂) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := hx
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hd : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have hD : weierstrass_expression_1 C x₁ y₁ - weierstrass_expression_1 C x₁ ((C • W).toAffine.negY x₁ y₁) =
        (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      simp only [weierstrass_expression_1]
      ring
    rw [slope_of_Y_ne rfl (by rwa [neg_y_change_of_variables, Ne, weierstrass_expression_eq_iff]), slope_of_Y_ne rfl hy,
      neg_y_change_of_variables, hD, mul_div_assoc', div_add' _ _ _ hd,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hu) hd) hd]
    simp only [negY, weierstrass_coordinate_3, weierstrass_expression_1, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hX : weierstrass_coordinate_3 C x₁ ≠ weierstrass_coordinate_3 C x₂ := by rwa [Ne, weierstrass_coordinate_eq_iff]
    have hsub : weierstrass_coordinate_3 C x₁ - weierstrass_coordinate_3 C x₂ = (C.u : K) ^ 2 * (x₁ - x₂) := by
      simp only [weierstrass_coordinate_3]
      ring
    have := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx, hsub]
    simp only [weierstrass_expression_1]
    field_simp
    ring

private lemma add_x_change_variables (x₁ x₂ ℓ : K) :
    W.toAffine.addX (weierstrass_coordinate_3 C x₁) (weierstrass_coordinate_3 C x₂) (C.u * ℓ + C.s) =
      weierstrass_coordinate_3 C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addX, weierstrass_coordinate_3, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma add_y_change_variables (x₁ x₂ y₁ ℓ : K) :
    W.toAffine.addY (weierstrass_coordinate_3 C x₁) (weierstrass_coordinate_3 C x₂) (weierstrass_expression_1 C x₁ y₁) (C.u * ℓ + C.s) =
      weierstrass_expression_1 C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addY, negAddY, negY, addX, weierstrass_coordinate_3, weierstrass_expression_1, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

private def map_affine_weierstrass_point : (C • W).toAffine.Point → W.toAffine.Point
  | 0 => 0
  | .some x y h => .some (weierstrass_coordinate_3 C x) (weierstrass_expression_1 C x y) ((nonsingular_variable_change_iff W C x y).2 h)

private def eval_at_generic_point [DecidableEq K] : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := map_affine_weierstrass_point W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [Point.add_of_Y_eq rfl rfl]
      exact (Point.add_of_Y_eq rfl (neg_y_change_of_variables W C x₁ y₂).symm).symm
    · have hxy' : ¬(weierstrass_coordinate_3 C x₁ = weierstrass_coordinate_3 C x₂ ∧
          weierstrass_expression_1 C x₁ y₁ = W.toAffine.negY (weierstrass_coordinate_3 C x₂) (weierstrass_expression_1 C x₂ y₂)) := by
        rintro ⟨hX, hY⟩
        rw [weierstrass_coordinate_eq_iff] at hX
        subst hX
        rw [neg_y_change_of_variables, weierstrass_expression_eq_iff] at hY
        exact hxy ⟨rfl, hY⟩
      rw [Point.add_some hxy]
      simp only [map_affine_weierstrass_point]
      rw [Point.add_some hxy']
      simp only [slope_change_variables W C h₁.1 h₂.1 hxy, add_x_change_variables, add_y_change_variables]

private lemma injective_map_affine_point : Function.Injective (map_affine_weierstrass_point W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals contradiction
  · rfl
  · simp only [map_affine_weierstrass_point, Point.some.injEq, weierstrass_coordinate_eq_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [weierstrass_expression_eq_iff] at h
    subst h
    rfl

private lemma surjective_map_affine_point : Function.Surjective (map_affine_weierstrass_point W C) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  set x' := (x - C.r) / (C.u : K) ^ 2
  set y' := (y - C.s * (x - C.r) - C.t) / (C.u : K) ^ 3
  have hX : weierstrass_coordinate_3 C x' = x := by
    simp only [weierstrass_coordinate_3, x']
    field_simp
    ring
  have hY : weierstrass_expression_1 C x' y' = y := by
    simp only [weierstrass_expression_1, x', y']
    field_simp
    ring
  refine ⟨.some x' y' ((nonsingular_variable_change_iff W C x' y').1 (by rwa [hX, hY])), ?_⟩
  simp only [map_affine_weierstrass_point, Point.some.injEq]
  exact ⟨hX, hY⟩

theorem serre_uniformity_statement_holds : serre_uniformity_statement := by
  intro K _ W C
  classical
  refine ⟨AddEquiv.ofBijective (eval_at_generic_point W C) ⟨injective_map_affine_point W C, surjective_map_affine_point W C⟩, ?_⟩
  rintro (_ | ⟨x, y, h⟩) hP
  · exact absurd rfl hP
  · rfl

end Corollaries_1
