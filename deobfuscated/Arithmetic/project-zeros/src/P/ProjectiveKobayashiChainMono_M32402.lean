module

public import P.MapPolynomialFamilyComp_M57794
public import P.EvalSumElimEqAlgebraMapMul_M21259
public import P.ExistsUnimodularTransform_M00810

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldMeasure_20

open Ari_102 com_125 com_125.Field MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

namespace NumberFieldMeasure_17

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

def unimodular_lift_polynomial (E : h.IntegralUnimodularLifts k) : L[X] := ∏ v, weighted_atlas_transform.matrix_row_polynomial (E.g v) 0

def lift_polynomial_1 (E : h.IntegralUnimodularLifts k) (v : Fin k) : L[X] := ∏ w ∈ Finset.univ.erase v, weighted_atlas_transform.matrix_row_polynomial (E.g w) 0

theorem row_polynomial_factor (E : h.IntegralUnimodularLifts k) (v : Fin k) : unimodular_lift_polynomial E = weighted_atlas_transform.matrix_row_polynomial (E.g v) 0 * lift_polynomial_1 E v :=
  (Finset.mul_prod_erase Finset.univ (fun w => weighted_atlas_transform.matrix_row_polynomial (E.g w) 0) (Finset.mem_univ v)).symm

theorem nat_degree_lift_polynomial_le (E : h.IntegralUnimodularLifts k) : (unimodular_lift_polynomial E).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ v, (weighted_atlas_transform.matrix_row_polynomial (E.g v) 0).natDegree ≤ ∑ _v : Fin k, 1 :=
        Finset.sum_le_sum fun v _ => weighted_atlas_transform.PolynomialMatrices_1.matrix_row_nat_degree_le_one _ 0
    _ = k := by simp

theorem nat_degree_lift_pow_le (E : h.IntegralUnimodularLifts k) (v : Fin k) (c : ℕ) : (lift_polynomial_1 E v ^ c).natDegree ≤ c * (k - 1) := by
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left c ?_)
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ w ∈ Finset.univ.erase v, (weighted_atlas_transform.matrix_row_polynomial (E.g w) 0).natDegree ≤ ∑ _w ∈ Finset.univ.erase v, 1 :=
        Finset.sum_le_sum fun w _ => weighted_atlas_transform.PolynomialMatrices_1.matrix_row_nat_degree_le_one _ 0
    _ = k - 1 := by simp [Finset.card_erase_of_mem]

theorem nat_degree_homogeneous_gradient_le (E : h.IntegralUnimodularLifts k) (j m : ℕ) : (unimodular_lift_polynomial E ^ j * X ^ m).natDegree ≤ k * j + m :=
  natDegree_mul_le.trans (add_le_add ((natDegree_pow_le.trans (Nat.mul_le_mul_left j (nat_degree_lift_polynomial_le E))).trans
    (le_of_eq (mul_comm j k))) (natDegree_X_pow_le m))

theorem lift_polynomial_constant_coeff_ne_zero (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) : (unimodular_lift_polynomial E).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, unimodular_lift_polynomial, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have := h₀.2 v
  simpa [weighted_atlas_transform.matrix_row_polynomial, weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials] using this

theorem map_lift_eq_matrix_row_polynomial (E : h.IntegralUnimodularLifts k) (v : Fin k) : (exists_monic_annihilator_of_commute E v).map (algebraMap (𝓞 L) L) = weighted_atlas_transform.matrix_row_polynomial (E.g v) 0 := by
  rw [exists_monic_annihilator_of_commute, weighted_atlas_transform.PolynomialMatrices_1.matrix_row_polynomial_map, E.cast v]

theorem weighted_monomial_expansion (E : h.IntegralUnimodularLifts k) (b : ℕ) : (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) =
    weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns (fun m : Fin (antilinear_part_eq k b) => unimodular_lift_polynomial E ^ ((antilinear_part_eq k b - 1 - m) / k) * X ^ (m : ℕ)) (antilinear_part_eq k b) := by
  ext r m
  simp only [toF, Matrix.map_apply, map_polynomial_family_comp, weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns]
  rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    exists_germ_action_hom, Polynomial.map_prod]
  simp only [map_lift_eq_matrix_row_polynomial]
  rfl

def sig (k b : ℕ) : Fin (k * b) ⊕ (Fin (antilinear_part_eq k b) ⊕ Fin (k * b)) ≃ Fin (antilinear_part_eq k (2 * b)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by unfold antilinear_part_eq; ring)))

theorem sig_inl_val {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inl m) : ℕ) = m := by simp [sig]

theorem sig_inr_inl_val {b : ℕ} (m : Fin (antilinear_part_eq k b)) : (sig k b (Sum.inr (Sum.inl m)) : ℕ) = k * b + m := by simp [sig]

theorem sig_inr_inr_val {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inr (Sum.inr m)) : ℕ) = k * b + (antilinear_part_eq k b + m) := by
  simp [sig]

def rectangular_block_matrix (E : h.IntegralUnimodularLifts k) (b : ℕ) : Matrix (Fin (antilinear_part_eq k (2 * b))) (Fin (k * b)) L :=
  (toF (map_polynomial_family_comp E (2 * b))).submatrix id fun m => sig k b (Sum.inl m)

def degree_doubling_matrix (E : h.IntegralUnimodularLifts k) (b : ℕ) : Matrix (Fin (antilinear_part_eq k (2 * b))) (Fin (antilinear_part_eq k b)) L :=
  (toF (map_polynomial_family_comp E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inl m))

def unimodular_lift_block_matrix (E : h.IntegralUnimodularLifts k) (b : ℕ) : Matrix (Fin (antilinear_part_eq k (2 * b))) (Fin (k * b)) L :=
  (toF (map_polynomial_family_comp E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inr m))

theorem reindex_matrix_by_sig (E : h.IntegralUnimodularLifts k) (b : ℕ) (y : Fin (k * b) ⊕ (Fin (antilinear_part_eq k b) ⊕ Fin (k * b)) → h.W.M.W) :
    arithmeticAction_1 h.W.M.W (toF (map_polynomial_family_comp E (2 * b)) : Matrix (Fin (antilinear_part_eq k (2 * b))) (Fin (antilinear_part_eq k (2 * b))) L) (y ∘ (sig k b).symm) =
      arithmeticAction_1 h.W.M.W (rectangular_block_matrix E b) (fun m => y (Sum.inl m)) + (arithmeticAction_1 h.W.M.W (degree_doubling_matrix E b) (fun m => y (Sum.inr (Sum.inl m))) +
        arithmeticAction_1 h.W.M.W (unimodular_lift_block_matrix E b) (fun m => y (Sum.inr (Sum.inr m)))) := by
  funext r
  simp only [Pi.add_apply, binary_map_apply_eq_sum, rectangular_block_matrix, degree_doubling_matrix, unimodular_lift_block_matrix, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp (sig k b), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem antilinear_dimension_eq (k b : ℕ) : antilinear_part_eq k b = 2 * (k * b) := by unfold antilinear_part_eq; ring

theorem antilinear_part_twice (k b : ℕ) : antilinear_part_eq k (2 * b) = 4 * (k * b) := by unfold antilinear_part_eq; ring

theorem weighted_power_product_bound (E : h.IntegralUnimodularLifts k) (hk : 0 < k) (b : ℕ) :
    rectangular_block_matrix E b = weighted_atlas_transform.rectangular_polynomial_matrix (unimodular_lift_polynomial E ^ (3 * b)) (k * b) (antilinear_part_eq k (2 * b)) *
      weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns (fun m : Fin (k * b) => unimodular_lift_polynomial E ^ ((antilinear_part_eq k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ))
        (k * b) := by
  have exists_weighted_homogeneous_monic_relation : ∀ m : Fin (k * b),
      (unimodular_lift_polynomial E ^ ((antilinear_part_eq k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (nat_degree_homogeneous_gradient_le E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (antilinear_part_eq k (2 * b) - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    rw [mul_tsub]
    rw [antilinear_part_twice] at h1 ⊢
    generalize (m : ℕ) = mv at h1 hm ⊢
    have spe_100 : k * (3 * b) = 3 * (k * b) := by ring
    rw [spe_100]
    generalize k * ((4 * (k * b) - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [weighted_atlas_transform.PolynomialMatrixAction.matrix_mul_test_columns _ exists_weighted_homogeneous_monic_relation]
  ext r m
  simp only [rectangular_block_matrix, Matrix.submatrix_apply, id, weighted_monomial_expansion, weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns, sig_inl_val]
  congr 1
  have h3 : 3 * b ≤ (antilinear_part_eq k (2 * b) - 1 - m) / k := by
    rw [Nat.le_div_iff_mul_le hk, antilinear_part_twice]
    have hm : (m : ℕ) < k * b := m.2
    have spe_100 : 3 * b * k = 3 * (k * b) := by ring
    rw [spe_100]
    generalize (m : ℕ) = mv at hm ⊢
    generalize k * b = K at hm ⊢
    omega
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h3]

theorem realization_matrix_bound (E : h.IntegralUnimodularLifts k) (hk : 0 < k) (b : ℕ) :
    degree_doubling_matrix E b = weighted_atlas_transform.rectangular_polynomial_matrix (unimodular_lift_polynomial E ^ b * X ^ (k * b)) (antilinear_part_eq k b) (antilinear_part_eq k (2 * b)) *
      (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) := by
  have exists_weighted_homogeneous_monic_relation : ∀ m : Fin (antilinear_part_eq k b), (unimodular_lift_polynomial E ^ ((antilinear_part_eq k b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < antilinear_part_eq k b := by
    intro m
    refine (nat_degree_homogeneous_gradient_le E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (antilinear_part_eq k b - 1 - m) k
    have hm := m.2
    generalize k * ((antilinear_part_eq k b - 1 - (m : ℕ)) / k) = A at h1 ⊢
    omega
  rw [weighted_monomial_expansion E b, weighted_atlas_transform.PolynomialMatrixAction.matrix_mul_test_columns _ exists_weighted_homogeneous_monic_relation]
  ext r m
  simp only [degree_doubling_matrix, Matrix.submatrix_apply, id, weighted_monomial_expansion, weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns, sig_inr_inl_val]
  congr 1
  have hj : (antilinear_part_eq k (2 * b) - 1 - (k * b + (m : ℕ))) / k = b + (antilinear_part_eq k b - 1 - m) / k := by
    have e1 : antilinear_part_eq k (2 * b) - 1 - (k * b + (m : ℕ)) = (antilinear_part_eq k b - 1 - m) + k * b := by
      have hm : (m : ℕ) < antilinear_part_eq k b := m.2
      generalize (m : ℕ) = mv at hm ⊢
      rw [antilinear_dimension_eq] at hm
      rw [antilinear_part_twice, antilinear_dimension_eq]
      generalize k * b = K at hm ⊢
      omega
    rw [e1, Nat.add_mul_div_left _ _ hk, add_comm]
  rw [hj, pow_add, pow_add]
  ring

theorem lift_power_columns_identity (E : h.IntegralUnimodularLifts k) (hk : 0 < k) (b : ℕ) :
    unimodular_lift_block_matrix E b = weighted_atlas_transform.rectangular_polynomial_matrix ((X : L[X]) ^ (3 * (k * b))) (k * b) (antilinear_part_eq k (2 * b)) *
      weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns (fun m : Fin (k * b) => unimodular_lift_polynomial E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b) := by
  have exists_weighted_homogeneous_monic_relation : ∀ m : Fin (k * b), (unimodular_lift_polynomial E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (nat_degree_homogeneous_gradient_le E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (k * b - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at h1 hm ⊢
    generalize k * ((k * b - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [weighted_atlas_transform.PolynomialMatrixAction.matrix_mul_test_columns _ exists_weighted_homogeneous_monic_relation]
  ext r m
  simp only [unimodular_lift_block_matrix, Matrix.submatrix_apply, id, weighted_monomial_expansion, weighted_atlas_transform.PolynomialMatrixAction.exists_independent_test_columns, sig_inr_inr_val]
  congr 1
  have hj : (antilinear_part_eq k (2 * b) - 1 - (k * b + (antilinear_part_eq k b + (m : ℕ)))) / k = (k * b - 1 - m) / k := by
    congr 1
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at hm ⊢
    rw [antilinear_part_twice, antilinear_dimension_eq]
    generalize k * b = K at hm ⊢
    omega
  have hx : k * b + (antilinear_part_eq k b + (m : ℕ)) = 3 * (k * b) + m := by rw [antilinear_dimension_eq]; ring
  rw [hj, hx, pow_add]
  ring

theorem prime_extension_step_shift_1 (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    unimodular_lift_subspace E z v a e = weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step (E.g v) (fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ))) e :=
  rfl

theorem projective_kobayashi_chain_mono (z : Fin k → h.W.M.F) (v : Fin k) (c : ℝ) :
    Monotone fun j : ℕ => (z v).step (c - (j : ℝ)) := fun i j hij =>
  (z v).anti (by have : (i : ℝ) ≤ j := (by exact_mod_cast hij); linarith)

theorem row_polynomial_eq_identity_row : (X : L[X]) = weighted_atlas_transform.matrix_row_polynomial (1 : Matrix (Fin 2) (Fin 2) L) 0 := by
  simp [weighted_atlas_transform.matrix_row_polynomial]

theorem row_cross_product_ne_zero (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (v : Fin k) :
    E.g v 0 0 * (1 : Matrix (Fin 2) (Fin 2) L) 0 1 - E.g v 0 1 * (1 : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := by
  have := h₀.2 v
  simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, mul_zero, mul_one, zero_add] at this
  simpa using this

theorem nat_degree_mul_monomial_bound (E : h.IntegralUnimodularLifts k) (hk : 0 < k) (v : Fin k) (b : ℕ) :
    (lift_polynomial_1 E v ^ b * X ^ (k * b)).natDegree + antilinear_part_eq k b ≤ antilinear_part_eq k (2 * b) - b := by
  have h1 := nat_degree_lift_pow_le E v b
  have h2 := natDegree_mul_le (p := lift_polynomial_1 E v ^ b) (q := (X : L[X]) ^ (k * b))
  have h3 := natDegree_X_pow_le (R := L) (k * b)
  have e1 : b * (k - 1) = k * b - b := by rw [mul_tsub, mul_one, mul_comm]
  have h_le_5319 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  rw [e1] at h1
  rw [antilinear_part_twice, antilinear_dimension_eq]
  generalize (lift_polynomial_1 E v ^ b * X ^ (k * b)).natDegree = D at h2 ⊢
  generalize (lift_polynomial_1 E v ^ b).natDegree = D1 at h1 h2
  generalize ((X : L[X]) ^ (k * b)).natDegree = D2 at h2 h3
  generalize k * b = K at h1 h3 h_le_5319 ⊢
  omega

theorem lift_polynomial_matrix_entry (E : h.IntegralUnimodularLifts k) (hk : 0 < k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ) (v : Fin k) :
    int_102.Sub.exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix (unimodular_lift_polynomial E ^ b * X ^ (k * b)) (antilinear_part_eq k b) (antilinear_part_eq k (2 * b)))
      (unimodular_lift_subspace E u v ((2 * b : ℕ) : ℤ) (antilinear_part_eq k (2 * b))) = unimodular_lift_subspace E u v (b : ℤ) (antilinear_part_eq k b) := by
  have hS : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 :=
    fun w hw => sub_ne_zero.mpr (E.exists_uniform_weight_relation (Finset.ne_of_mem_erase hw).symm)
  have hsum : ∑ _w ∈ Finset.univ.erase v, b = k * b - b := by
    simp [Finset.card_erase_of_mem, Nat.sub_mul]
  have h_le_5319 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have number_field_polynomial_4 : antilinear_part_eq k (2 * b) = (antilinear_part_eq k (2 * b) - b) + b := by
    rw [antilinear_part_twice]; generalize k * b = K at h_le_5319 ⊢; omega
  have double_block_equiv_1 : antilinear_part_eq k (2 * b) - b = (antilinear_part_eq k b + k * b) + ∑ _w ∈ Finset.univ.erase v, b := by
    rw [hsum, antilinear_part_twice, antilinear_dimension_eq]; generalize k * b = K at h_le_5319 ⊢; omega
  have h_le_3344 : ((X : L[X]) ^ (k * b)).natDegree + antilinear_part_eq k b ≤ antilinear_part_eq k b + k * b := by
    rw [natDegree_X_pow, add_comm]
  have hF : unimodular_lift_polynomial E ^ b * X ^ (k * b) = weighted_atlas_transform.matrix_row_polynomial (E.g v) 0 ^ b * (lift_polynomial_1 E v ^ b * X ^ (k * b)) := by
    rw [row_polynomial_factor E v, mul_pow, mul_assoc]
  have hU : ∀ j : ℕ, (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - ((j + b : ℕ) : ℝ)) =
      (u v).step ((((b : ℕ) : ℤ) : ℝ) - (j : ℝ)) := fun j => by
    congr 1; push_cast; ring
  rw [prime_extension_step_shift_1, prime_extension_step_shift_1, hF, ← weighted_atlas_transform.PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ (nat_degree_mul_monomial_bound E hk v b), ← int_102.Sub.matrix_pullback_comp,
    com_125.matrix_row_power_shift (E.det v) b _ _ _ number_field_polynomial_4]
  simp only [hU]
  rw [← weighted_atlas_transform.PolynomialMatrixAction.polynomial_coefficient_matrix_mul (lift_polynomial_1 E v ^ b) h_le_3344 (antilinear_part_eq k (2 * b) - b), ← int_102.Sub.matrix_pullback_comp]
  rw [show lift_polynomial_1 E v ^ b = ∏ w ∈ Finset.univ.erase v, weighted_atlas_transform.matrix_row_polynomial (E.g w) 0 ^ b by rw [lift_polynomial_1, Finset.prod_pow]]
  rw [com_125.row_minor_estimate (E.det v) (projective_kobayashi_chain_mono u v _) E.g (fun _ => b) (Finset.univ.erase v) hS _ _ double_block_equiv_1]
  rw [row_polynomial_eq_identity_row, com_125.coefficient_matrix_map_mul (E.det v) (projective_kobayashi_chain_mono u v _) (row_cross_product_ne_zero E h₀ v) (k * b) (antilinear_part_eq k b) _ rfl]

theorem lift_power_matrix_decomposition (E : h.IntegralUnimodularLifts k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (antilinear_part_eq k b))).map (weighted_atlas_transform.rectangular_polynomial_matrix (unimodular_lift_polynomial E ^ b * X ^ (k * b)) (antilinear_part_eq k b) (antilinear_part_eq k (2 * b))) ≤
      weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step (E.g v) U (antilinear_part_eq k (2 * b)) := by
  have h_le_5319 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have number_field_polynomial_4 : antilinear_part_eq k (2 * b) = (antilinear_part_eq k (2 * b) - b) + b := by
    rw [antilinear_part_twice]; generalize k * b = K at h_le_5319 ⊢; omega
  rw [show unimodular_lift_polynomial E ^ b * X ^ (k * b) = weighted_atlas_transform.matrix_row_polynomial (E.g v) 0 ^ b * (lift_polynomial_1 E v ^ b * X ^ (k * b)) by
    rw [row_polynomial_factor E v, mul_pow, mul_assoc]]
  exact coefficient_matrix_map (E.det v) hU _ (nat_degree_mul_monomial_bound E hk v b) number_field_polynomial_4

theorem weighted_transform_degree_bound (E : h.IntegralUnimodularLifts k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + 3 * b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (k * b))).map (weighted_atlas_transform.rectangular_polynomial_matrix (unimodular_lift_polynomial E ^ (3 * b)) (k * b) (antilinear_part_eq k (2 * b))) ≤
      weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step (E.g v) U (antilinear_part_eq k (2 * b)) := by
  have h_le_5319 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hQ : (lift_polynomial_1 E v ^ (3 * b)).natDegree + k * b ≤ antilinear_part_eq k (2 * b) - 3 * b := by
    have h1 := nat_degree_lift_pow_le E v (3 * b)
    have e1 : 3 * b * (k - 1) = 3 * (k * b) - 3 * b := by rw [mul_tsub, mul_one]; ring_nf
    rw [e1] at h1
    rw [antilinear_part_twice]
    generalize (lift_polynomial_1 E v ^ (3 * b)).natDegree = D at h1 ⊢
    generalize k * b = K at h1 h_le_5319 ⊢
    omega
  have hE : antilinear_part_eq k (2 * b) = (antilinear_part_eq k (2 * b) - 3 * b) + 3 * b := by
    rw [antilinear_part_twice]; generalize k * b = K at h_le_5319 ⊢; omega
  rw [show unimodular_lift_polynomial E ^ (3 * b) = weighted_atlas_transform.matrix_row_polynomial (E.g v) 0 ^ (3 * b) * lift_polynomial_1 E v ^ (3 * b) by rw [row_polynomial_factor E v, mul_pow]]
  exact coefficient_matrix_map (E.det v) hU _ hQ hE

theorem weighted_polynomial_matrix_reindex (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (b : ℕ) (v : Fin k) {U : ℕ → h.W.M.Sub Unit}
    (hU : Monotone U) :
    int_102.Sub.exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix ((X : L[X]) ^ (3 * (k * b))) (k * b) (antilinear_part_eq k (2 * b))) (weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step (E.g v) U (antilinear_part_eq k (2 * b))) =
      weighted_atlas_transform.PolynomialMatrices_2.prime_ideal_extension_step (E.g v) U (k * b) := by
  rw [row_polynomial_eq_identity_row]
  exact com_125.coefficient_matrix_map_mul (E.det v) hU (row_cross_product_ne_zero E h₀ v) _ _ _ (by rw [antilinear_part_twice]; ring)

end NumberFieldMeasure_17

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldMeasure_20
