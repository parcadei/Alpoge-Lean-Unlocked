import Mathlib
import P.NumberFieldCoordinateConditions_M83901
import P.DerivEqSubBaseValue_M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I

open scoped MatrixGroups

namespace MatrixAction_1

noncomputable section

def modular_triple_action (g : SL(2, ℤ)) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![p 0 * (g 0 0 : ℂ) ^ 2 - p 1 * (g 0 0 : ℂ) * (g 0 1 : ℂ) + p 2 * (g 0 1 : ℂ) ^ 2,
    -2 * p 0 * (g 0 0 : ℂ) * (g 1 0 : ℂ) + p 1 * ((g 0 0 : ℂ) * (g 1 1 : ℂ) + (g 0 1 : ℂ) * (g 1 0 : ℂ))
      - 2 * p 2 * (g 0 1 : ℂ) * (g 1 1 : ℂ),
    p 0 * (g 1 0 : ℂ) ^ 2 - p 1 * (g 1 0 : ℂ) * (g 1 1 : ℂ) + p 2 * (g 1 1 : ℂ) ^ 2]

def complexify_rational_triple (q : Fin 3 → ℚ) : Fin 3 → ℂ := fun j => (q j : ℂ)

theorem exists_sum_variables_mul (p : Fin 3 → ℂ) :
    p = p 0 • complexify_rational_triple ![1, 0, 0] + p 1 • complexify_rational_triple ![0, 1, 0] + p 2 • complexify_rational_triple ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [complexify_rational_triple]

theorem complex_push_cast (g : SL(2, ℤ)) (q : Fin 3 → ℚ) : modular_triple_action g (complexify_rational_triple q) = complexify_rational_triple (push g q) := by
  ext j; fin_cases j <;> simp [modular_triple_action, push, complexify_rational_triple]

theorem complex_push_add (g : SL(2, ℤ)) (p q : Fin 3 → ℂ) : modular_triple_action g (p + q) = modular_triple_action g p + modular_triple_action g q := by
  ext j; fin_cases j <;> simp [modular_triple_action] <;> ring

theorem complex_push_smul (g : SL(2, ℤ)) (c : ℂ) (p : Fin 3 → ℂ) : modular_triple_action g (c • p) = c • modular_triple_action g p := by
  ext j; fin_cases j <;> simp [modular_triple_action] <;> ring

theorem complex_extension_add (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p q : Fin 3 → ℂ) :
    complex_coordinate_transform_2 θ (p + q) = complex_coordinate_transform_2 θ p + complex_coordinate_transform_2 θ q := by
  ext j; simp [complex_coordinate_transform_2, Fin.sum_univ_three]; ring

theorem coordinate_transform_smul (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (c : ℂ) (p : Fin 3 → ℂ) :
    complex_coordinate_transform_2 θ (c • p) = c • complex_coordinate_transform_2 θ p := by
  ext j; simp [complex_coordinate_transform_2, Fin.sum_univ_three]; ring

theorem complex_extension_cast (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (q : Fin 3 → ℚ) :
    complex_coordinate_transform_2 θ (complexify_rational_triple q) = complexify_rational_triple (θ q) := by
  have hq : q = q 0 • Pi.single 0 1 + q 1 • Pi.single 1 1 + q 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  have hθ : θ q = q 0 • θ (Pi.single 0 1) + q 1 • θ (Pi.single 1 1) + q 2 • θ (Pi.single 2 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul]
  ext j
  rw [hθ]
  simp [complex_coordinate_transform_2, complexify_rational_triple, Fin.sum_univ_three]

theorem complex_extension_intertwines_push (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) (p : Fin 3 → ℂ) :
    complex_coordinate_transform_2 θ (modular_triple_action g p) = modular_triple_action h (complex_coordinate_transform_2 θ p) := by
  rw [exists_sum_variables_mul p]
  simp only [complex_push_add, complex_push_smul, complex_extension_add, coordinate_transform_smul, complex_push_cast, complex_extension_cast, hyp]

theorem quadratic_eval_smul_1 (c : ℂ) (p : Fin 3 → ℂ) (w : ℂ) : quadratic_eval (c • p) w = c * quadratic_eval p w := by
  simp [quadratic_eval]; ring

theorem special_linear_det_cast (g : SL(2, ℤ)) : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℂ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem modular_denominator_ne_zero_3 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ matrix_point_compatibility) : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  have twisted_real_part_cosine_bound := congrArg Complex.re h
  have hz' : 0 < z.im := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at has_fderiv_at_im_of_has_deriv_at
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.zero_re] at twisted_real_part_cosine_bound
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at with h1 | h1
    · exact h1
    · linarith
  rw [hc, zero_mul, zero_add] at twisted_real_part_cosine_bound
  have dif_105 := g.det_coe
  rw [Matrix.det_fin_two] at dif_105
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  have hd' : g 1 1 = 0 := by exact_mod_cast twisted_real_part_cosine_bound
  rw [hc', hd'] at dif_105
  simp at dif_105

theorem mobius_quadratic_vector_transform (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) :
    (![exists_polynomial_mobius_transform g z ^ 2, -2 * exists_polynomial_mobius_transform g z, 1] : Fin 3 → ℂ) =
      (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹ • modular_triple_action g ![z ^ 2, -2 * z, 1] := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : exists_polynomial_mobius_transform g z = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hz ⊢
  rw [hm]
  ext j; fin_cases j
  · simp only [modular_triple_action, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta]
    field_simp
    ring
  · simp only [modular_triple_action, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one]
    field_simp
    rw [hD]
    ring
  · simp only [modular_triple_action, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk]
    field_simp
    rw [hD]
    ring

theorem quadratic_eval_mobius_transform (h : SL(2, ℤ)) (p : Fin 3 → ℂ) {w : ℂ}
    (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    quadratic_eval (modular_triple_action h p) (exists_polynomial_mobius_transform h w) * ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2 = quadratic_eval p w := by
  have hd := special_linear_det_cast h
  have e0 : ∀ Z : ℂ, quadratic_eval (modular_triple_action h p) Z =
      p 0 * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) ^ 2 +
        p 1 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) +
          p 2 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) ^ 2 := by
    intro Z; simp [quadratic_eval, modular_triple_action]; ring
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (h 1 0 : ℂ) * w + (h 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : exists_polynomial_mobius_transform h w = ((h 0 0 : ℂ) * w + (h 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hw ⊢
  have e1 : (h 0 0 : ℂ) - (h 1 0 : ℂ) * exists_polynomial_mobius_transform h w = 1 / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination hd
  have e2 : (h 1 1 : ℂ) * exists_polynomial_mobius_transform h w - (h 0 1 : ℂ) = w / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination w * hd
  rw [e0, e1, e2]
  simp only [quadratic_eval]
  field_simp

theorem subspace_weight_mobius_transform (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) {z w : ℂ}
    (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    subspace_weight θ (exists_polynomial_mobius_transform g z) (exists_polynomial_mobius_transform h w) * (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2 *
      ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2) = subspace_weight θ z w := by
  unfold subspace_weight
  rw [mobius_quadratic_vector_transform g hz, coordinate_transform_smul, complex_extension_intertwines_push θ g h hyp, quadratic_eval_smul_1, ← quadratic_eval_mobius_transform h _ hw]
  field_simp

theorem discriminant_mobius (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ matrix_point_compatibility) :
    complex_factor (exists_polynomial_mobius_transform g z) = ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 12 * complex_factor z := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  have h1 := EllipticFunctionArithmetic.I.mobius_transform_eq_smul g τ
  have h2 := (EllipticFunctionArithmetic.J.ModularFunctionAnalysis.modular_function_and_discriminant_smul g τ).2
  rw [hτ] at h1 h2
  unfold complex_factor
  rw [h1, UpperHalfPlane.ofComplex_apply, ← hτ, UpperHalfPlane.ofComplex_apply, h2, hτ]

theorem quadratic_action_property : differential_relation_hypothesis := by
  intro θ g h hyp z hz w hw
  have h_ne_zero_105 := modular_denominator_ne_zero_3 g hz
  have h_loc_9557 := modular_denominator_ne_zero_3 h hw
  have hP := subspace_weight_mobius_transform θ g h hyp h_ne_zero_105 h_loc_9557
  unfold projective_residue_value
  rw [discriminant_mobius g hz, discriminant_mobius h hw, ← hP]
  ring

end

end MatrixAction_1

theorem complex_matrix_compatibility : differential_relation_hypothesis := MatrixAction_1.quadratic_action_property

end EllipticFunctionArithmetic.I
