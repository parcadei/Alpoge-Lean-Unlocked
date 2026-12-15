module
public import P.DetImPos_M71312
public import P.HomogeneousGradientEstimate_M30006
public import P.ExistsHermitianQuadraticPotential_M06904
public import P.RelationTermValueTwo_M47064
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.MatrixPolynomial_3

open ExtendedRiemannHypothesis_1.Filter

theorem coeff_taylor_eq_sum (t : ℝ) (p : ℝ[X]) (r k : ℕ) (hp : p.natDegree ≤ r) :
    (taylor t p).coeff k =
      ∑ i ∈ Finset.range (r + 1), ((i.choose k : ℕ) : ℝ) * t ^ (i - k) * p.coeff i := by
  rw [taylor_coeff, hasseDeriv_apply,
    sum_over_range' p (f := fun i a => monomial (i - k) (((i.choose k : ℕ) : ℝ) * a))
      (fun n => by simp) (r + 1) (by omega), eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial]
  ring

theorem index_defined_or_last (v : Fin 3) : (∃ t : ℤ, faithful_killing_representation v = some t) ∨ v = 2 := by
  fin_cases v
  · exact Or.inl ⟨-1, rfl⟩
  · exact Or.inl ⟨-2, rfl⟩
  · exact Or.inr rfl

theorem linear_fraction_nat_degree_le_one (x β : ℝ) : (C x + C β * X).natDegree ≤ 1 := by
  rw [add_comm]
  exact natDegree_linear_le

theorem relation_term_degree_le_one_1 (v : Fin 3) : (relation_term_value v).natDegree ≤ 1 := by
  rcases index_defined_or_last v with ⟨t, h⟩ | rfl
  · simp only [relation_term_value, h]
    exact linear_fraction_nat_degree_le_one _ _
  · rw [RealPolynomial.relation_term_value_two]
    exact linear_fraction_nat_degree_le_one _ _

theorem auxiliary_term_degree_le_one (v : Fin 3) : (le_of_index_le v).natDegree ≤ 1 := by
  rcases index_defined_or_last v with ⟨t, h⟩ | rfl
  · simp only [le_of_index_le, h]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · rw [RealPolynomial.third_coefficient_eq_constant, natDegree_C]
    exact zero_le_one

theorem nat_degree_homogeneous_gradient_le (r : ℕ) (v : Fin 3) (l : ℕ) (hl : l ≤ r) :
    (PolynomialMatrices.homogeneous_gradient_estimate r v l).natDegree ≤ r := by
  unfold PolynomialMatrices.homogeneous_gradient_estimate
  have h1 := natDegree_pow_le_of_le (r - l) (relation_term_degree_le_one_1 v)
  have h2 := natDegree_pow_le_of_le l (auxiliary_term_degree_le_one v)
  have h3 := natDegree_C_mul_le (Real.sqrt ((r.choose l : ℕ) : ℝ)) (relation_term_value v ^ (r - l))
  have h4 := natDegree_mul_le (p := C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * relation_term_value v ^ (r - l))
    (q := le_of_index_le v ^ l)
  omega

theorem taylor_relation_term {v : Fin 3} {t : ℤ} (h : faithful_killing_representation v = some t) :
    taylor (t : ℝ) (relation_term_value v) = C (la v) + C ((extract_matrix_block + residue_bound * t) / la v) * X := by
  have hl := RealPolynomial.lambda_pos_1 v
  have hsq : la v * la v = ProductCoordinateModel t t := by
    rw [← sq, RealPolynomial.lambda_sq_1, RealPolynomial.product_coordinate_eq_scaled h]
  have e : (residue_polynomial_constant + extract_matrix_block * t) / la v + (extract_matrix_block + residue_bound * t) / la v * t = la v := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hl.ne', hsq]
    simp only [ProductCoordinateModel]
    ring
  simp only [relation_term_value, h, map_add, taylor_C, taylor_mul, taylor_X]
  set p := (residue_polynomial_constant + extract_matrix_block * (t : ℝ)) / la v
  set q := (extract_matrix_block + residue_bound * (t : ℝ)) / la v
  rw [← e, map_add, map_mul]
  ring

theorem taylor_auxiliary_term {v : Fin 3} {t : ℤ} (h : faithful_killing_representation v = some t) :
    taylor (t : ℝ) (le_of_index_le v) = C (Real.sqrt det / la v) * X := by
  simp only [le_of_index_le, h, taylor_mul, taylor_C, map_sub, taylor_X]
  ring

theorem automorphy_polynomial_expansion {v : Fin 3} {t : ℤ} (h : faithful_killing_representation v = some t) (r l : ℕ) :
    taylor (t : ℝ) (PolynomialMatrices.homogeneous_gradient_estimate r v l) = C (Real.sqrt ((r.choose l : ℕ) : ℝ)) *
      (C (la v) + C ((extract_matrix_block + residue_bound * t) / la v) * X) ^ (r - l) *
        (C (Real.sqrt det / la v) * X) ^ l := by
  rw [PolynomialMatrices.homogeneous_gradient_estimate, taylor_mul, taylor_mul, taylor_C, taylor_pow, taylor_pow, taylor_relation_term h,
    taylor_auxiliary_term h]

theorem coeff_mul_scaled_monomial (a x β c : ℝ) (m l k : ℕ) :
    (C a * (C x + C β * X) ^ m * (C c * X) ^ l).coeff k =
      if l ≤ k then (C a * (C x + C β * X) ^ m * C (c ^ l)).coeff (k - l) else 0 := by
  rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow']

theorem coeff_affine_pow_self (x β : ℝ) (m : ℕ) : ((C x + C β * X) ^ m).coeff m = β ^ m := by
  have h := coeff_pow_of_natDegree_le (m := m) (linear_fraction_nat_degree_le_one x β)
  rw [mul_one] at h
  rw [h]
  simp

theorem coeff_affine_pow_eq_zero (x β : ℝ) (m n : ℕ) (h : m < n) : ((C x + C β * X) ^ m).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt ((natDegree_pow_le_of_le m (linear_fraction_nat_degree_le_one x β)).trans (mul_one m).le) h)

theorem representation_entry_of_some {v : Fin 3} {t : ℤ} (h : faithful_killing_representation v = some t) (r : ℕ) (k l : Fin (r + 1)) :
    (generator_matrix (R := ℝ) r v * fin_100 r v) k l = (taylor (t : ℝ) (PolynomialMatrices.homogeneous_gradient_estimate r v l)).coeff k := by
  rw [coeff_taylor_eq_sum _ _ r _ (nat_degree_homogeneous_gradient_le r v l (Nat.lt_succ_iff.mp l.isLt))]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => ((i.choose k : ℕ) : ℝ) * (t : ℝ) ^ (i - k) *
    (PolynomialMatrices.homogeneous_gradient_estimate r v l).coeff i) (r + 1))
  simp only [Matrix.mul_apply, generator_matrix, h, translation_matrix, PolynomialMatrices.coefficient_eq_gradient_coeff]
  all_goals rfl

theorem representation_entry_formula (r : ℕ) (k l : Fin (r + 1)) :
    (generator_matrix (R := ℝ) r 2 * fin_100 r 2) k l = (PolynomialMatrices.homogeneous_gradient_estimate r 2 l).coeff (r - k) := by
  have h2 : faithful_killing_representation 2 = none := rfl
  rw [Matrix.mul_apply]
  simp only [generator_matrix, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, PolynomialMatrices.coefficient_eq_gradient_coeff, Fin.val_rev]
  congr 1
  omega

theorem coeff_affine_power_scaled (r l n : ℕ) :
    (PolynomialMatrices.homogeneous_gradient_estimate r 2 l).coeff n = Real.sqrt ((r.choose l : ℕ) : ℝ) *
      ((C (extract_matrix_block / la 2) + C (residue_bound / la 2) * X) ^ (r - l)).coeff n * (Real.sqrt det / la 2) ^ l := by
  rw [PolynomialMatrices.homogeneous_gradient_estimate, RealPolynomial.relation_term_value_two, RealPolynomial.third_coefficient_eq_constant, ← C_pow, coeff_mul_C, coeff_C_mul]

theorem residue_div_last_scale : residue_bound / la 2 = la 2 := by
  rw [div_eq_iff (RealPolynomial.lambda_pos_1 2).ne', ← sq, RealPolynomial.lambda_sq_1, RealPolynomial.residue_bound_eq_scaled]

theorem third_le_scale (v : Fin 3) : (1 / 3 : ℝ) ≤ la v := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), la]
  apply Real.sqrt_le_sqrt
  fin_cases v <;> norm_num [exists_bounded_projective_scaling, A]

theorem third_le_sqrt_det_div_scale (v : Fin 3) : (1 / 3 : ℝ) ≤ Real.sqrt det / la v := by
  have hla := RealPolynomial.lambda_pos_1 v
  rw [le_div_iff₀ hla, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 3 * la v)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, RealPolynomial.lambda_sq_1, RealPolynomial.det_apply_eq_det_map]
  fin_cases v <;> norm_num [exists_bounded_projective_scaling, A]

theorem sum_weighted_sq_eq_dot_product {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    ∑ l, w l * (Mᵀ *ᵥ z) l ^ 2 = z ⬝ᵥ ((M * Matrix.diagonal w * Mᵀ) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem sum_quadratic_form {n : ℕ} (c : Fin 3 → ℝ) (Y : Fin 3 → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    ∑ v, c v * (z ⬝ᵥ (Y v *ᵥ z)) = z ⬝ᵥ ((∑ v, c v • Y v) *ᵥ z) := by
  simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

end ExtendedRiemannHypothesis_1.Filter.MatrixPolynomial_3

namespace ExtendedRiemannHypothesis_1.Filter

theorem derivation_cross_mul_of_cyclic : det = ∏ v, A v := RealPolynomial.derivation_cross_mul_of_cyclic

theorem product_coordinate_eq_scaled {v : Fin 3} {t : ℤ} (h : faithful_killing_representation v = some t) : ProductCoordinateModel t t = exists_bounded_projective_scaling v * A v :=
  RealPolynomial.product_coordinate_eq_scaled h

theorem residue_bound_eq_scaled : residue_bound = exists_bounded_projective_scaling 2 * A 2 := RealPolynomial.residue_bound_eq_scaled

theorem lambda_sq_1 (v : Fin 3) : la v ^ 2 = exists_bounded_projective_scaling v * A v := RealPolynomial.lambda_sq_1 v

theorem eval_relation_pair_sum (v : Fin 3) (σ τ : ℝ) :
    ProductCoordinateModel σ τ = (relation_term_value v).eval σ * (relation_term_value v).eval τ + (le_of_index_le v).eval σ * (le_of_index_le v).eval τ :=
  RealPolynomial.eval_relation_pair_sum v σ τ

theorem sum_relation_eval_eq_product (σ τ : ℝ) : ∑ v, exists_bounded_projective_scaling v * ((relation_term_value v).eval σ * (relation_term_value v).eval τ) = ProductCoordinateModel σ τ :=
  RealPolynomial.sum_relation_eval_eq_product σ τ

theorem coefficient_matrix_mul_transpose (r : ℕ) (v : Fin 3) : fin_100 r v * (fin_100 r v)ᵀ = automorphy_coefficient_locus r :=
  PolynomialMatrices.coefficient_matrix_mul_transpose r v

theorem sum_mul_transpose_eq_smul (r : ℕ) :
    ∑ v, exists_bounded_projective_scaling v • (fin_100 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (fin_100 r v)ᵀ) = (r : ℝ) • automorphy_coefficient_locus r :=
  PolynomialMatrices.sum_mul_transpose_eq_smul r

theorem translation_matrix_of_lt (r : ℕ) (v : Fin 3) {k l : Fin (r + 1)} (h : k < l) :
    (generator_matrix (R := ℝ) r v * fin_100 r v) k l = 0 := by
  have exists_compatible_local_transform : (k : ℕ) < l := h
  have hl := l.isLt
  rcases MatrixPolynomial_3.index_defined_or_last v with ⟨t, ht⟩ | rfl
  · rw [MatrixPolynomial_3.representation_entry_of_some ht, MatrixPolynomial_3.automorphy_polynomial_expansion ht, MatrixPolynomial_3.coeff_mul_scaled_monomial, if_neg (by omega)]
  · rw [MatrixPolynomial_3.representation_entry_formula, MatrixPolynomial_3.coeff_affine_power_scaled, MatrixPolynomial_3.coeff_affine_pow_eq_zero _ _ _ _ (by omega),
      mul_zero, zero_mul]

theorem translation_matrix_diag (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    (generator_matrix (R := ℝ) r v * fin_100 r v) l l = sd r v l := by
  rcases MatrixPolynomial_3.index_defined_or_last v with ⟨t, ht⟩ | rfl
  · rw [MatrixPolynomial_3.representation_entry_of_some ht, MatrixPolynomial_3.automorphy_polynomial_expansion ht, MatrixPolynomial_3.coeff_mul_scaled_monomial, if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mul_zero, add_zero, sd]
  · rw [MatrixPolynomial_3.representation_entry_formula, MatrixPolynomial_3.coeff_affine_power_scaled, MatrixPolynomial_3.coeff_affine_pow_self, MatrixPolynomial_3.residue_div_last_scale]
    rfl

theorem third_pow_le_sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : (1 / 3 : ℝ) ^ r ≤ sd r v l := by
  have hlr : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have h1 : (1 : ℝ) ≤ Real.sqrt ((r.choose l : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.choose_pos hlr
  have h2 := MatrixPolynomial_3.third_le_scale v
  have h3 := MatrixPolynomial_3.third_le_sqrt_det_div_scale v
  have e : (1 / 3 : ℝ) ^ r = 1 * (1 / 3) ^ (r - (l : ℕ)) * (1 / 3) ^ (l : ℕ) := by
    rw [one_mul, ← pow_add, Nat.sub_add_cancel hlr]
  rw [e, sd]
  gcongr

theorem coefficient_matrix_det_is_unit (r : ℕ) (v : Fin 3) : IsUnit (fin_100 r v).det := by
  have hT : (generator_matrix (R := ℝ) r v * fin_100 r v).det = ∏ l, sd r v l := by
    rw [Matrix.det_of_isLowerTriangular _
      (by intro i j h; exact translation_matrix_of_lt r v (OrderDual.toDual_lt_toDual.mp h))]
    exact Finset.prod_congr rfl fun l _ => translation_matrix_diag r v l
  have eva_108 : (generator_matrix (R := ℝ) r v * fin_100 r v).det ≠ 0 := by
    rw [hT]
    exact Finset.prod_ne_zero_iff.mpr fun l _ =>
      (lt_of_lt_of_le (by positivity) (third_pow_le_sd r v l)).ne'
  rw [Matrix.det_mul] at eva_108
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul eva_108)

theorem is_unit_automorphy_det (r : ℕ) : IsUnit (automorphy_coefficient_locus r).det := by
  rw [← PolynomialMatrices.coefficient_matrix_mul_transpose r 0, Matrix.det_mul, Matrix.det_transpose]
  exact (coefficient_matrix_det_is_unit r 0).mul (coefficient_matrix_det_is_unit r 0)

theorem inverse_eq_transpose_mul_inverse (r : ℕ) (v : Fin 3) : (fin_100 r v)⁻¹ = (fin_100 r v)ᵀ * (automorphy_coefficient_locus r)⁻¹ := by
  have h1 : (fin_100 r v)⁻¹ * fin_100 r v = 1 := Matrix.nonsing_inv_mul _ (coefficient_matrix_det_is_unit r v)
  have h2 : automorphy_coefficient_locus r * (automorphy_coefficient_locus r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (is_unit_automorphy_det r)
  calc (fin_100 r v)⁻¹ = (fin_100 r v)⁻¹ * (automorphy_coefficient_locus r * (automorphy_coefficient_locus r)⁻¹) := by rw [h2, Matrix.mul_one]
    _ = ((fin_100 r v)⁻¹ * fin_100 r v) * (fin_100 r v)ᵀ * (automorphy_coefficient_locus r)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc            (fin_100 r v),
          PolynomialMatrices.coefficient_matrix_mul_transpose]
    _ = (fin_100 r v)ᵀ * (automorphy_coefficient_locus r)⁻¹ := by rw [h1, Matrix.one_mul]

theorem automorphy_mul_inv_mul_vec (r : ℕ) (y : Fin (r + 1) → ℝ) : automorphy_coefficient_locus r *ᵥ ((automorphy_coefficient_locus r)⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (is_unit_automorphy_det r), Matrix.one_mulVec]

theorem sum_sq_inverse_mul_vec (r : ℕ) (v : Fin 3) (y : Fin (r + 1) → ℝ) :
    ∑ l, ((fin_100 r v)⁻¹ *ᵥ y) l ^ 2 = ApproximateQuadraticForm r y := by
  have h := MatrixPolynomial_3.sum_weighted_sq_eq_dot_product (fin_100 r v) (fun _ => 1) ((automorphy_coefficient_locus r)⁻¹ *ᵥ y)
  rw [Matrix.diagonal_one, Matrix.mul_one, PolynomialMatrices.coefficient_matrix_mul_transpose, automorphy_mul_inv_mul_vec,
    dotProduct_comm] at h
  rw [inverse_eq_transpose_mul_inverse, ← Matrix.mulVec_mulVec, ApproximateQuadraticForm, ← h]
  simp only [one_mul]

theorem inverse_matrix_sum_sq (r : ℕ) (y : Fin (r + 1) → ℝ) :
    ∑ v, exists_bounded_projective_scaling v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((fin_100 r v)⁻¹ *ᵥ y) l ^ 2 =
      r * ApproximateQuadraticForm r y := by
  have wed_100 : ∀ v, ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((fin_100 r v)⁻¹ *ᵥ y) l ^ 2 =
      ((automorphy_coefficient_locus r)⁻¹ *ᵥ y) ⬝ᵥ ((fin_100 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
        (fin_100 r v)ᵀ) *ᵥ ((automorphy_coefficient_locus r)⁻¹ *ᵥ y)) := fun v => by
    rw [inverse_eq_transpose_mul_inverse, ← Matrix.mulVec_mulVec]
    exact MatrixPolynomial_3.sum_weighted_sq_eq_dot_product _ _ _
  simp only [wed_100]
  refine (MatrixPolynomial_3.sum_quadratic_form exists_bounded_projective_scaling (fun v => fin_100 r v *
    Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) * (fin_100 r v)ᵀ)
    ((automorphy_coefficient_locus r)⁻¹ *ᵥ y)).trans ?_
  beta_reduce
  rw [PolynomialMatrices.sum_mul_transpose_eq_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    automorphy_mul_inv_mul_vec, ApproximateQuadraticForm, dotProduct_comm]

theorem quadratic_form_norm_comparison : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (y : Fin (r + 1) → ℝ),
    ApproximateQuadraticForm r y ≤ C ^ r * ∑ l, y l ^ 2 ∧ ∑ l, y l ^ 2 ≤ C ^ r * ApproximateQuadraticForm r y := by
  obtain ⟨K, hK, hb⟩ := PolynomialMatrixIndexSets.coefficient_matrix_norm_comparison
  refine ⟨K, hK, fun r y => ?_⟩
  have hy : fin_100 r 2 *ᵥ ((fin_100 r 2)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (coefficient_matrix_det_is_unit r 2), Matrix.one_mulVec]
  have hq := sum_sq_inverse_mul_vec r 2 y
  obtain ⟨h1, h2⟩ := hb r ((fin_100 r 2)⁻¹ *ᵥ y)
  rw [hy, hq] at h1
  rw [hy, hq] at h2
  exact ⟨h2, h1⟩

theorem sum_log_diagonal_scale_independent (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) :=
  LogarithmicFilterBounds.sum_log_diagonal_scale_independent r v v'

theorem weighted_log_sum_bound_2 (r : ℕ) (v' : Fin 3) :
    ∑ v, exists_bounded_projective_scaling v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (rational_matrix_point_condition r : ℝ) * recursive_weight_bound :=
  LogarithmicFilterBounds.weighted_log_sum_bound_2 r v'

theorem sum_log_local_scale : ∑ v, exists_bounded_projective_scaling v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = recursive_weight_bound :=
  LogarithmicFilterBounds.sum_log_local_scale

end ExtendedRiemannHypothesis_1.Filter
