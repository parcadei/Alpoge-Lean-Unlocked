module
public import P.IndexedCoordinatePolynomialNeZero_M14306

@[expose] public section

namespace w_arith.V.PolynomialFieldExtensions

open MvPolynomial AbcStatement_1

variable (k : ℕ)

theorem log_derivation_div {K : Type} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : D (a / b) / (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  have key : D (a / b) = (D a - a / b * D b) / b := by
    rw [eq_div_iff hb]
    linear_combination -h
  rw [key]
  field_simp

theorem det_diagonal_add_rank_one {K : Type} [Field K] (d w v : Fin k → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j).det =
      (∏ i, d i) * (1 + ∑ i, v i * (w i / d i)) := by
  have h : (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j) =
      Matrix.diagonal d * (1 + Matrix.replicateCol (Fin 1) (fun i => w i / d i) * Matrix.replicateRow (Fin 1) v) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs with hij
    · subst hij; field_simp [hd i]
    · field_simp [hd i]; ring
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (fun i => w i / d i) v
  rw [dotProduct] at h1
  convert h1 using 3
  ext i j
  simp [Matrix.mul_apply]

section PolynomialDegree_8

variable {k}

theorem coordinate_derivative_first_eq_zero (j : Fin k) : coordinate_derivation_basis k j (indexed_coordinate_polynomial_2 k 0) = 0 := by
  simp [indexed_coordinate_polynomial_2]

theorem coordinate_eval_succ (i j : Fin k) :
    coordinate_derivation_basis k j (indexed_coordinate_polynomial_2 k i.castSucc.succ) = if i = j then 1 else 0 := by
  rw [indexed_coordinate_polynomial_2, substitution_cast_succ_eq_var, coordinate_derivation_x]

theorem coordinate_eval_last (j : Fin k) : coordinate_derivation_basis k j (indexed_coordinate_polynomial_2 k (Fin.last (k + 1))) = -1 := by
  simp [indexed_coordinate_polynomial_2, coordinate_derivation_x]

end PolynomialDegree_8

def index_pair_map : Fin (k + 2) → Fin k → Fin (k + 2) × Fin (k + 2) :=
  Fin.cases (fun j => (j.castSucc.succ, Fin.last (k + 1)))
    (Fin.lastCases (motive := fun _ => Fin k → Fin (k + 2) × Fin (k + 2)) (fun j => (j.castSucc.succ, 0))
      (fun m j => if j = m then (Fin.last (k + 1), 0) else (j.castSucc.succ, 0)))

noncomputable def parameter_variable (o : Fin (k + 2)) (j : Fin k) : rational_function_field_over_rat k :=
  indexed_coordinate_polynomial_2 k (index_pair_map k o j).1 / indexed_coordinate_polynomial_2 k (index_pair_map k o j).2

def rational_weight_1 (o : Fin (k + 2)) : ℚ := if o = Fin.last (k + 1) then 1 else -1

section DifferentialExactness

variable {k}

theorem coordinate_derivative_eq_ite_inv (i j : Fin k) :
    coordinate_derivation_basis k j (indexed_coordinate_polynomial_2 k i.castSucc.succ) / indexed_coordinate_polynomial_2 k i.castSucc.succ =
      if i = j then (indexed_coordinate_polynomial_2 k i.castSucc.succ)⁻¹ else 0 := by
  rw [coordinate_eval_succ]; split_ifs <;> simp

theorem last_coordinate_eq_neg_inv (j : Fin k) :
    coordinate_derivation_basis k j (indexed_coordinate_polynomial_2 k (Fin.last (k + 1))) / indexed_coordinate_polynomial_2 k (Fin.last (k + 1)) =
      -(indexed_coordinate_polynomial_2 k (Fin.last (k + 1)))⁻¹ := by
  rw [coordinate_eval_last, neg_div, one_div]

theorem indexed_coordinate_zero_eq_one : indexed_coordinate_polynomial_2 k 0 = 1 := by simp [indexed_coordinate_polynomial_2]

theorem coordinate_product_identity : ∏ i, indexed_coordinate_polynomial_2 k i =
    (∏ i : Fin k, indexed_coordinate_polynomial_2 k i.castSucc.succ) * indexed_coordinate_polynomial_2 k (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, indexed_coordinate_zero_eq_one, one_mul, Fin.succ_last]

theorem coordinate_sum_eq_neg_one_sub_last : ∑ i : Fin k, indexed_coordinate_polynomial_2 k i.castSucc.succ =
    -1 - indexed_coordinate_polynomial_2 k (Fin.last (k + 1)) := by
  have h := sum_indexed_coordinate_eq_zero k
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, indexed_coordinate_zero_eq_one, Fin.succ_last] at h
  linear_combination h

theorem coordinate_product_ne_zero_1 : ∏ i : Fin k, indexed_coordinate_polynomial_2 k i.castSucc.succ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => indexed_coordinate_polynomial_ne_zero k _

theorem coordinate_derivative_ratio (o : Fin (k + 2)) (i j : Fin k) :
    coordinate_derivation_basis k j (parameter_variable k o i) / parameter_variable k o i =
      coordinate_derivation_basis k j (indexed_coordinate_polynomial_2 k (index_pair_map k o i).1) / indexed_coordinate_polynomial_2 k (index_pair_map k o i).1 -
        coordinate_derivation_basis k j (indexed_coordinate_polynomial_2 k (index_pair_map k o i).2) / indexed_coordinate_polynomial_2 k (index_pair_map k o i).2 :=
  log_derivation_div _ (indexed_coordinate_polynomial_ne_zero k _) (indexed_coordinate_polynomial_ne_zero k _)

theorem coordinate_eq_factor_mul (o : Fin (k + 2)) :
    (Matrix.of fun i j => coordinate_derivation_basis k j (parameter_variable k o i) / parameter_variable k o i).det * ∏ i, indexed_coordinate_polynomial_2 k i =
      rational_weight_1 k o * indexed_coordinate_polynomial_2 k o := by
  have hs0 := indexed_coordinate_polynomial_ne_zero k (Fin.last (k + 1))
  have exc_101 : ∀ i : Fin k, (indexed_coordinate_polynomial_2 k i.castSucc.succ)⁻¹ ≠ 0 :=
    fun i => inv_ne_zero (indexed_coordinate_polynomial_ne_zero k _)
  have hP := coordinate_product_ne_zero_1 (k := k)
  rw [coordinate_product_identity]
  induction o using Fin.cases with
  | zero =>
    have hM : (Matrix.of fun i j => coordinate_derivation_basis k j (parameter_variable k 0 i) / parameter_variable k 0 i) =
        Matrix.of fun i j => (if i = j then (indexed_coordinate_polynomial_2 k i.castSucc.succ)⁻¹ else 0) +
          (indexed_coordinate_polynomial_2 k (Fin.last (k + 1)))⁻¹ * 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, coordinate_derivative_ratio]
      simp only [index_pair_map, Fin.cases_zero]
      rw [coordinate_derivative_eq_ite_inv, last_coordinate_eq_neg_inv]
      ring
    have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h => by simpa using congrArg Fin.val h
    rw [hM, det_diagonal_add_rank_one k _ _ _ exc_101, Finset.prod_inv_distrib, rational_weight_1, if_neg h0, indexed_coordinate_zero_eq_one]
    have hS : ∑ i : Fin k, 1 * ((indexed_coordinate_polynomial_2 k (Fin.last (k + 1)))⁻¹ / (indexed_coordinate_polynomial_2 k i.castSucc.succ)⁻¹) =
        (∑ i : Fin k, indexed_coordinate_polynomial_2 k i.castSucc.succ) / indexed_coordinate_polynomial_2 k (Fin.last (k + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hS, coordinate_sum_eq_neg_one_sub_last]
    field_simp
    ring
  | succ o =>
    induction o using Fin.lastCases with
    | last =>
      have hM : (Matrix.of fun i j => coordinate_derivation_basis k j (parameter_variable k (Fin.last k).succ i) /
            parameter_variable k (Fin.last k).succ i) =
          Matrix.of fun i j => (if i = j then (indexed_coordinate_polynomial_2 k i.castSucc.succ)⁻¹ else 0) + 0 * 0 := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, coordinate_derivative_ratio]
        simp only [index_pair_map, Fin.cases_succ, Fin.lastCases_last]
        rw [coordinate_derivative_eq_ite_inv, coordinate_derivative_first_eq_zero]
        ring
      rw [hM, det_diagonal_add_rank_one k _ _ _ exc_101, Finset.prod_inv_distrib, rational_weight_1, if_pos (Fin.succ_last k)]
      rw [Fin.succ_last]
      simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one, Rat.cast_one, one_mul]
      field_simp
    | cast m =>
      have hM : (Matrix.of fun i j => coordinate_derivation_basis k j (parameter_variable k m.castSucc.succ i) /
            parameter_variable k m.castSucc.succ i) =
          Matrix.of fun i j => (if i = j then (indexed_coordinate_polynomial_2 k i.castSucc.succ)⁻¹ else 0) +
            (if i = m then 1 else 0) * (-(indexed_coordinate_polynomial_2 k (Fin.last (k + 1)))⁻¹ -
              if j = m then (indexed_coordinate_polynomial_2 k m.castSucc.succ)⁻¹ else 0) := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, coordinate_derivative_ratio]
        simp only [index_pair_map, Fin.cases_succ, Fin.lastCases_castSucc]
        by_cases has_fderiv_at_im_of_has_deriv_at : i = m
        · subst has_fderiv_at_im_of_has_deriv_at
          simp only [if_true]
          rw [last_coordinate_eq_neg_inv, coordinate_derivative_first_eq_zero]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp only [if_neg has_fderiv_at_im_of_has_deriv_at]
          rw [coordinate_derivative_eq_ite_inv, coordinate_derivative_first_eq_zero]
          ring
      have eva_108 : m.castSucc.succ ≠ Fin.last (k + 1) := by
        rw [← Fin.succ_last]; exact fun h => (Fin.castSucc_lt_last m).ne (Fin.succ_injective _ h)
      rw [hM, det_diagonal_add_rank_one k _ _ _ exc_101, Finset.prod_inv_distrib, rational_weight_1, if_neg eva_108]
      have hS : ∑ i : Fin k, (-(indexed_coordinate_polynomial_2 k (Fin.last (k + 1)))⁻¹ -
            if i = m then (indexed_coordinate_polynomial_2 k m.castSucc.succ)⁻¹ else 0) *
            ((if i = m then 1 else 0) / (indexed_coordinate_polynomial_2 k i.castSucc.succ)⁻¹) =
          (-(indexed_coordinate_polynomial_2 k (Fin.last (k + 1)))⁻¹ - (indexed_coordinate_polynomial_2 k m.castSucc.succ)⁻¹) *
            indexed_coordinate_polynomial_2 k m.castSucc.succ := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      rw [hS]
      have hm0 := indexed_coordinate_polynomial_ne_zero k m.castSucc.succ
      field_simp
      ring

theorem coordinate_product_regular (o : Fin (k + 2)) :
    @Eq (rational_function_field_over_rat k) ((coefficient_field_pair k).der_117 (parameter_variable k o))
      (rational_weight_1 k o * indexed_coordinate_polynomial_2 k o / ∏ i, indexed_coordinate_polynomial_2 k i) :=
  eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ => indexed_coordinate_polynomial_ne_zero k i)
    (coordinate_eq_factor_mul o)

end DifferentialExactness

end w_arith.V.PolynomialFieldExtensions
