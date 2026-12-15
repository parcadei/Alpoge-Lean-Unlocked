module
public import P.ExistsBoundedProjectiveScaling_M83858

@[expose] public section

open Polynomial
open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.RealPolynomial

theorem projective_scaling_mul_pos (v : Fin 3) : 0 < exists_bounded_projective_scaling v * A v := by
  fin_cases v <;> norm_num [exists_bounded_projective_scaling, A]

theorem lambda_pos_1 (v : Fin 3) : 0 < la v := Real.sqrt_pos.2 (projective_scaling_mul_pos v)

theorem lambda_sq_1 (v : Fin 3) : la v ^ 2 = exists_bounded_projective_scaling v * A v := Real.sq_sqrt (projective_scaling_mul_pos v).le

theorem det_apply_eq_det_map : det = 4 / 125 := by norm_num [det, residue_polynomial_constant, extract_matrix_block, residue_bound]

theorem det_im_pos : 0 < det := by rw [det_apply_eq_det_map]; norm_num

theorem sq_sqrt_det : Real.sqrt det ^ 2 = det := Real.sq_sqrt det_im_pos.le

theorem derivation_cross_mul_of_cyclic : det = ∏ v, A v := by
  rw [Fin.prod_univ_three, det_apply_eq_det_map]; norm_num [A]

theorem product_coordinate_eq_scaled {v : Fin 3} {t : ℤ} (h : faithful_killing_representation v = some t) : ProductCoordinateModel t t = exists_bounded_projective_scaling v * A v := by
  fin_cases v <;> simp [faithful_killing_representation] at h <;> subst h <;> norm_num [ProductCoordinateModel, exists_bounded_projective_scaling, A, residue_polynomial_constant, extract_matrix_block, residue_bound]

theorem residue_bound_eq_scaled : residue_bound = exists_bounded_projective_scaling 2 * A 2 := by norm_num [residue_bound, exists_bounded_projective_scaling, A]

theorem linear_polynomial_at_neg_one : relation_term_value 0 = C ((residue_polynomial_constant + extract_matrix_block * (-1)) / la 0) + C ((extract_matrix_block + residue_bound * (-1)) / la 0) * X := by
  simp [relation_term_value, faithful_killing_representation]

theorem linear_polynomial_at_neg_two : relation_term_value 1 = C ((residue_polynomial_constant + extract_matrix_block * (-2)) / la 1) + C ((extract_matrix_block + residue_bound * (-2)) / la 1) * X := by
  simp [relation_term_value, faithful_killing_representation]

theorem relation_term_value_two : relation_term_value 2 = C (extract_matrix_block / la 2) + C (residue_bound / la 2) * X := by
  simp [relation_term_value, faithful_killing_representation]

theorem linear_polynomial_at_zero : le_of_index_le 0 = C (Real.sqrt det / la 0) * (X - C (-1)) := by
  simp [le_of_index_le, faithful_killing_representation]

theorem linear_polynomial_at_one : le_of_index_le 1 = C (Real.sqrt det / la 1) * (X - C (-2)) := by
  simp [le_of_index_le, faithful_killing_representation]

theorem third_coefficient_eq_constant : le_of_index_le 2 = C (Real.sqrt det / la 2) := by
  simp [le_of_index_le, faithful_killing_representation]

theorem quadratic_pair_factorization {ℓ s q d a b t σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d * ((σ - t) * (τ - t)) = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) =
      ((a + b * σ) * (a + b * τ) + s ^ 2 * ((σ - t) * (τ - t))) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem normalized_quadratic_identity {ℓ s q d a b σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) =
      ((a + b * σ) * (a + b * τ) + s ^ 2) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem eval_relation_pair_sum (v : Fin 3) (σ τ : ℝ) :
    ProductCoordinateModel σ τ = (relation_term_value v).eval σ * (relation_term_value v).eval τ + (le_of_index_le v).eval σ * (le_of_index_le v).eval τ := by
  fin_cases v
  · show ProductCoordinateModel σ τ = (relation_term_value 0).eval σ * (relation_term_value 0).eval τ + (le_of_index_le 0).eval σ * (le_of_index_le 0).eval τ
    rw [linear_polynomial_at_neg_one, linear_polynomial_at_zero]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine quadratic_pair_factorization (lambda_pos_1 0).ne' (lambda_sq_1 0) sq_sqrt_det ?_
    rw [det_apply_eq_det_map]; norm_num [ProductCoordinateModel, exists_bounded_projective_scaling, A, residue_polynomial_constant, extract_matrix_block, residue_bound]; ring
  · show ProductCoordinateModel σ τ = (relation_term_value 1).eval σ * (relation_term_value 1).eval τ + (le_of_index_le 1).eval σ * (le_of_index_le 1).eval τ
    rw [linear_polynomial_at_neg_two, linear_polynomial_at_one]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine quadratic_pair_factorization (lambda_pos_1 1).ne' (lambda_sq_1 1) sq_sqrt_det ?_
    rw [det_apply_eq_det_map]; norm_num [ProductCoordinateModel, exists_bounded_projective_scaling, A, residue_polynomial_constant, extract_matrix_block, residue_bound]; ring
  · show ProductCoordinateModel σ τ = (relation_term_value 2).eval σ * (relation_term_value 2).eval τ + (le_of_index_le 2).eval σ * (le_of_index_le 2).eval τ
    rw [relation_term_value_two, third_coefficient_eq_constant]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    refine normalized_quadratic_identity (lambda_pos_1 2).ne' (lambda_sq_1 2) sq_sqrt_det ?_
    rw [det_apply_eq_det_map]; norm_num [ProductCoordinateModel, exists_bounded_projective_scaling, A, residue_polynomial_constant, extract_matrix_block, residue_bound]; ring

theorem scaled_product_div_sq {ℓ q α a b σ τ : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) :
    α * ((a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ)) = α / q * ((a + b * σ) * (a + b * τ)) := by
  rw [← hq]
  field_simp

theorem sum_relation_eval_eq_product (σ τ : ℝ) : ∑ v, exists_bounded_projective_scaling v * ((relation_term_value v).eval σ * (relation_term_value v).eval τ) = ProductCoordinateModel σ τ := by
  rw [Fin.sum_univ_three, linear_polynomial_at_neg_one, linear_polynomial_at_neg_two, relation_term_value_two]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [scaled_product_div_sq (lambda_pos_1 0).ne' (lambda_sq_1 0), scaled_product_div_sq (lambda_pos_1 1).ne' (lambda_sq_1 1),
    scaled_product_div_sq (lambda_pos_1 2).ne' (lambda_sq_1 2)]
  norm_num [ProductCoordinateModel, exists_bounded_projective_scaling, A, residue_polynomial_constant, extract_matrix_block, residue_bound]
  ring

end ExtendedRiemannHypothesis_1.Filter.RealPolynomial
