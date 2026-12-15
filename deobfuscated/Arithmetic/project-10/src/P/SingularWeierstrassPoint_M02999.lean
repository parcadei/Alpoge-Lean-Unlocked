module

public import P.IsEtalePolynomialPresentation_M20256

@[expose] public section

namespace Corollaries_1.WeierstrassEquation

open WeierstrassCurve Polynomial

open scoped Classical

section small_range_integral_bound

variable {L : Type*} [Field L]

structure SingularWeierstrassPoint (E : WeierstrassCurve L) (x₀ y₀ : L) : Prop where
  eqn : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ = x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆
  dX : E.a₁ * y₀ = 3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄
  lift_radius : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0

variable {E : WeierstrassCurve L} {x₀ y₀ : L}

lemma translated_singular_curve_equation (h : SingularWeierstrassPoint E x₀ y₀) (x y : L) :
    E.toAffine.Equation x y ↔ (y - y₀) ^ 2 + E.a₁ * (x - x₀) * (y - y₀) -
      (E.a₂ + 3 * x₀) * (x - x₀) ^ 2 = (x - x₀) ^ 3 := by
  rw [Affine.equation_iff]
  constructor <;> intro hxy
  · linear_combination hxy - h.eqn - (x - x₀) * h.dX - (y - y₀) * h.lift_radius
  · linear_combination hxy + h.eqn + (x - x₀) * h.dX + (y - y₀) * h.lift_radius

lemma nonsingular_ne_singular (h : SingularWeierstrassPoint E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : ¬(x = x₀ ∧ y = y₀) := by
  rintro ⟨rfl, rfl⟩
  rcases ((Affine.nonsingular_iff' _ _).1 hn).2 with h1 | h1
  · exact h1 (by linear_combination h.dX)
  · exact h1 h.lift_radius

lemma nonsingular_x_sub_singular_x_ne_zero (h : SingularWeierstrassPoint E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : x - x₀ ≠ 0 := by
  intro hu
  have hs := (translated_singular_curve_equation h x y).1 hn.1
  have wed_100 : (y - y₀) ^ 2 = 0 := by rw [hu] at hs; linear_combination hs
  exact nonsingular_ne_singular h hn
    ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 wed_100)⟩

def polynomial_condition_of_analytic_hypotheses (x₀ y₀ γ x y : L) : L := (y - y₀) - γ * (x - x₀)

lemma coordinate_neg_y_eq_neg (h : SingularWeierstrassPoint E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (x y : L) : polynomial_condition_of_analytic_hypotheses x₀ y₀ α x (E.toAffine.negY x y) = -polynomial_condition_of_analytic_hypotheses x₀ y₀ β x y := by
  simp only [polynomial_condition_of_analytic_hypotheses, Affine.negY]
  linear_combination -h.lift_radius - (x - x₀) * hsum

lemma tangent_factors_mul_eq_cube (h : SingularWeierstrassPoint E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (height_bound_prod : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hxy : E.toAffine.Equation x y) :
    polynomial_condition_of_analytic_hypotheses x₀ y₀ α x y * polynomial_condition_of_analytic_hypotheses x₀ y₀ β x y = (x - x₀) ^ 3 := by
  have hs := (translated_singular_curve_equation h x y).1 hxy
  simp only [polynomial_condition_of_analytic_hypotheses]
  linear_combination hs - (x - x₀) * (y - y₀) * hsum + (x - x₀) ^ 2 * height_bound_prod

lemma auxiliary_polynomials_ne_zero (h : SingularWeierstrassPoint E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (height_bound_prod : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hn : E.toAffine.Nonsingular x y) :
    polynomial_condition_of_analytic_hypotheses x₀ y₀ α x y ≠ 0 ∧ polynomial_condition_of_analytic_hypotheses x₀ y₀ β x y ≠ 0 := by
  have hm := tangent_factors_mul_eq_cube h hsum height_bound_prod hn.1
  have hu := nonsingular_x_sub_singular_x_ne_zero h hn
  have h3 : (x - x₀) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  rw [← hm] at h3
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩

lemma weierstrass_slope_identity (h : SingularWeierstrassPoint E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂) :
    y₂ - y₀ = ℓ * (x₂ - x₀) + (y₁ - y₀ - ℓ * (x₁ - x₀)) ∧
    (x₁ - x₀) * (x₂ - x₀) + (x₁ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) +
        (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) =
      -(y₁ - y₀ - ℓ * (x₁ - x₀)) * (2 * ℓ + E.a₁) ∧
    (x₁ - x₀) * (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) = (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 := by
  have H := Affine.addPolynomial_slope h₁ h₂ hxy
  rw [← hℓ] at H
  have H0 := congrArg (Polynomial.eval x₀) H
  have H1 := congrArg (Polynomial.eval (x₀ + 1)) H
  simp only [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, eval_neg, eval_mul,
    eval_sub, eval_add, eval_pow, eval_C, eval_X, Affine.addX] at H0 H1
  simp only [Affine.addX]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
      have := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
      subst hx this
      ring
    · rw [hℓ, Affine.slope_of_X_ne hx]
      have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      field_simp
      ring
  · linear_combination H1 - H0 - h.dX - ℓ * h.lift_radius
  · linear_combination -H0 + h.eqn + (y₁ - y₀ - ℓ * (x₁ - x₀)) * h.lift_radius

lemma singular_tangent_slope_relation (h : SingularWeierstrassPoint E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ γ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hγ : γ ^ 2 + E.a₁ * γ - (E.a₂ + 3 * x₀) = 0) :
    polynomial_condition_of_analytic_hypotheses x₀ y₀ γ x₁ y₁ * polynomial_condition_of_analytic_hypotheses x₀ y₀ γ x₂ y₂ *
        polynomial_condition_of_analytic_hypotheses x₀ y₀ γ (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) =
      (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 3 := by
  obtain ⟨exc_100, intertwine_transformed_operator, h_loc_4200⟩ := weierstrass_slope_identity h h₁ h₂ hxy hℓ
  simp only [polynomial_condition_of_analytic_hypotheses, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((y₁ - y₀ - γ * (x₁ - x₀)) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      γ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀))) * exc_100 +
    (ℓ - γ) ^ 3 * h_loc_4200 + (ℓ - γ) ^ 2 * (y₁ - y₀ - ℓ * (x₁ - x₀)) * intertwine_transformed_operator +
    (ℓ - γ) * (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * hγ

lemma singular_chord_slope_identity (h : SingularWeierstrassPoint E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ α : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hsum : α + α = -E.a₁) (height_bound_prod : α * α = -(E.a₂ + 3 * x₀)) :
    (x₁ - x₀) * polynomial_condition_of_analytic_hypotheses x₀ y₀ α x₂ y₂ *
        polynomial_condition_of_analytic_hypotheses x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (x₂ - x₀) * polynomial_condition_of_analytic_hypotheses x₀ y₀ α x₁ y₁ *
        polynomial_condition_of_analytic_hypotheses x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (E.toAffine.addX x₁ x₂ ℓ - x₀) * polynomial_condition_of_analytic_hypotheses x₀ y₀ α x₁ y₁ * polynomial_condition_of_analytic_hypotheses x₀ y₀ α x₂ y₂ =
    0 := by
  obtain ⟨exc_100, intertwine_transformed_operator, h_loc_4200⟩ := weierstrass_slope_identity h h₁ h₂ hxy hℓ
  simp only [polynomial_condition_of_analytic_hypotheses, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((x₁ - x₀) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      α * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀)) +
      (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀) * (y₁ - y₀ - α * (x₁ - x₀))) * exc_100 +
    3 * (ℓ - α) ^ 2 * h_loc_4200 + 2 * (ℓ - α) * (y₁ - y₀ - ℓ * (x₁ - x₀)) * intertwine_transformed_operator +
    (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * ((2 * α - ℓ) * hsum - height_bound_prod)

end small_range_integral_bound

section h_arg_13936

variable {L : Type*} [Field L] {E : WeierstrassCurve L} {x₀ y₀ α β : L}

noncomputable def affine_function_ratio (x₀ y₀ α β : L) : E.toAffine.Point → L
  | .zero => 1
  | .some x y _ => polynomial_condition_of_analytic_hypotheses x₀ y₀ α x y / polynomial_condition_of_analytic_hypotheses x₀ y₀ β x y

noncomputable def frame_evaluation_point (x₀ y₀ α : L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => (x - x₀) / polynomial_condition_of_analytic_hypotheses x₀ y₀ α x y

lemma affine_function_ratio_ne_zero (h : SingularWeierstrassPoint E x₀ y₀) (hsum : α + β = -E.a₁)
    (height_bound_prod : α * β = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) : affine_function_ratio x₀ y₀ α β P ≠ 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact one_ne_zero
  · exact div_ne_zero (auxiliary_polynomials_ne_zero h hsum height_bound_prod hn).1
      (auxiliary_polynomials_ne_zero h hsum height_bound_prod hn).2

lemma affine_function_ratio_add (h : SingularWeierstrassPoint E x₀ y₀) (hsum : α + β = -E.a₁)
    (height_bound_prod : α * β = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    affine_function_ratio x₀ y₀ α β (P + Q) = affine_function_ratio x₀ y₀ α β P * affine_function_ratio x₀ y₀ α β Q := by
  have hα : α ^ 2 + E.a₁ * α - (E.a₂ + 3 * x₀) = 0 := by linear_combination α * hsum - height_bound_prod
  have hβ : β ^ 2 + E.a₁ * β - (E.a₂ + 3 * x₀) = 0 := by linear_combination β * hsum - height_bound_prod
  have hsum' : β + α = -E.a₁ := by linear_combination hsum
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  · obtain ⟨hα₂, h_loc_19997⟩ := auxiliary_polynomials_ne_zero h hsum height_bound_prod h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (1 : L) = _
      simp only [affine_function_ratio]
      rw [coordinate_neg_y_eq_neg h hsum, coordinate_neg_y_eq_neg h hsum']
      field_simp
    · rw [Affine.Point.add_some hxy]
      simp only [affine_function_ratio]
      obtain ⟨hα₁, hβ₁⟩ := auxiliary_polynomials_ne_zero h hsum height_bound_prod h₁
      obtain ⟨hα₃, h_arg_45⟩ := auxiliary_polynomials_ne_zero h hsum height_bound_prod (Affine.nonsingular_add h₁ h₂ hxy)
      have hA := singular_tangent_slope_relation h h₁.1 h₂.1 hxy rfl hα
      have hB := singular_tangent_slope_relation h h₁.1 h₂.1 hxy rfl hβ
      simp only [Affine.addY] at hα₃ h_arg_45 ⊢
      rw [coordinate_neg_y_eq_neg h hsum] at hα₃ ⊢
      rw [coordinate_neg_y_eq_neg h hsum'] at h_arg_45 ⊢
      rw [div_mul_div_comm, div_eq_div_iff h_arg_45 (mul_ne_zero hβ₁ h_loc_19997)]
      linear_combination hA - hB

lemma frame_evaluation_add (h : SingularWeierstrassPoint E x₀ y₀) (hsum : α + α = -E.a₁)
    (height_bound_prod : α * α = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    frame_evaluation_point x₀ y₀ α (P + Q) = frame_evaluation_point x₀ y₀ α P + frame_evaluation_point x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (zero_add _).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · obtain ⟨hα₂, -⟩ := auxiliary_polynomials_ne_zero h hsum height_bound_prod h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (0 : L) = _
      simp only [frame_evaluation_point]
      rw [coordinate_neg_y_eq_neg h hsum, div_neg, neg_add_cancel]
    · rw [Affine.Point.add_some hxy]
      simp only [frame_evaluation_point]
      obtain ⟨hα₁, -⟩ := auxiliary_polynomials_ne_zero h hsum height_bound_prod h₁
      obtain ⟨hα₃, -⟩ := auxiliary_polynomials_ne_zero h hsum height_bound_prod (Affine.nonsingular_add h₁ h₂ hxy)
      have hS := singular_chord_slope_identity h h₁.1 h₂.1 hxy rfl hsum height_bound_prod
      simp only [Affine.addY] at hα₃ ⊢
      rw [coordinate_neg_y_eq_neg h hsum] at hα₃ ⊢
      rw [div_add_div _ _ hα₁ hα₂, div_eq_div_iff hα₃ (mul_ne_zero hα₁ hα₂)]
      linear_combination hS

noncomputable def nodal_point_hom (h : SingularWeierstrassPoint E x₀ y₀) (hsum : α + β = -E.a₁)
    (height_bound_prod : α * β = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ Additive Lˣ where
  toFun P := Additive.ofMul (Units.mk0 (affine_function_ratio x₀ y₀ α β P) (affine_function_ratio_ne_zero h hsum height_bound_prod P))
  map_zero' := by
    show Additive.ofMul _ = Additive.ofMul 1
    congr 1
    ext
    rfl
  map_add' P Q := by
    show Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    ext
    exact affine_function_ratio_add h hsum height_bound_prod P Q

noncomputable def cuspidal_point_hom (h : SingularWeierstrassPoint E x₀ y₀) (hsum : α + α = -E.a₁)
    (height_bound_prod : α * α = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ L where
  toFun := frame_evaluation_point x₀ y₀ α
  map_zero' := rfl
  map_add' := frame_evaluation_add h hsum height_bound_prod

lemma affine_function_ratio_zsmul (h : SingularWeierstrassPoint E x₀ y₀) (hsum : α + β = -E.a₁)
    (height_bound_prod : α * β = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    affine_function_ratio x₀ y₀ α β (z • P) = affine_function_ratio x₀ y₀ α β P ^ z := by
  show ((Additive.toMul (nodal_point_hom h hsum height_bound_prod (z • P)) : Lˣ) : L) =
    ((Additive.toMul (nodal_point_hom h hsum height_bound_prod P) : Lˣ) : L) ^ z
  rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]

lemma frame_evaluation_zsmul (h : SingularWeierstrassPoint E x₀ y₀) (hsum : α + α = -E.a₁)
    (height_bound_prod : α * α = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    frame_evaluation_point x₀ y₀ α (z • P) = z * frame_evaluation_point x₀ y₀ α P := by
  show cuspidal_point_hom h hsum height_bound_prod (z • P) = z * cuspidal_point_hom h hsum height_bound_prod P
  rw [map_zsmul, zsmul_eq_mul]

lemma eq_zero_of_affine_ratio_eq_one (h : SingularWeierstrassPoint E x₀ y₀) (eva_108 : α ≠ β)
    (P : E.toAffine.Point) (hP : affine_function_ratio x₀ y₀ α β P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [affine_function_ratio] at hP
    have hβ : polynomial_condition_of_analytic_hypotheses x₀ y₀ β x y ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hP
      exact zero_ne_one hP
    have he := (div_eq_one_iff_eq hβ).1 hP
    simp only [polynomial_condition_of_analytic_hypotheses] at he
    have hm : (β - α) * (x - x₀) = 0 := by linear_combination he
    rcases mul_eq_zero.1 hm with h1 | h1
    · exact eva_108 (sub_eq_zero.1 h1).symm
    · exact nonsingular_x_sub_singular_x_ne_zero h hn h1

lemma eq_zero_of_frame_evaluation_eq_zero (h : SingularWeierstrassPoint E x₀ y₀) (hsum : α + α = -E.a₁)
    (height_bound_prod : α * α = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) (hP : frame_evaluation_point x₀ y₀ α P = 0) :
    P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [frame_evaluation_point] at hP
    rcases div_eq_zero_iff.1 hP with h1 | h1
    · exact nonsingular_x_sub_singular_x_ne_zero h hn h1
    · exact (auxiliary_polynomials_ne_zero h hsum height_bound_prod hn).1 h1

lemma affine_ratio_swap (P : E.toAffine.Point) :
    affine_function_ratio x₀ y₀ β α P = (affine_function_ratio x₀ y₀ α β P)⁻¹ := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact inv_one.symm
  · exact (inv_div _ _).symm

end h_arg_13936

end Corollaries_1.WeierstrassEquation
