module

public import P.RestrictionEstimateOfLocalBounds_M01098

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.subspace_bound_condition
open MvPolynomial Corollaries_1.DifferentialMatrixModel

private def eval_polynomial_direction (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (v : Fin 2 ⊕ Fin 10 → ℚ)
    (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) : ℚ :=
  ∑ l, v l * aeval P (pderiv (.inr l) p)

private lemma directional_eval_add_2 (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    eval_polynomial_direction P v (p + q) = eval_polynomial_direction P v p + eval_polynomial_direction P v q := by
  simp [eval_polynomial_direction, mul_add, Finset.sum_add_distrib]

private lemma eval_direction_sub (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    eval_polynomial_direction P v (p - q) = eval_polynomial_direction P v p - eval_polynomial_direction P v q := by
  simp [eval_polynomial_direction, mul_sub, Finset.sum_sub_distrib]

private lemma directional_eval_one (P v) : eval_polynomial_direction P v 1 = 0 := by
  simp [eval_polynomial_direction]

private lemma directional_eval_square (P v) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    eval_polynomial_direction P v (p ^ 2) = 2 * aeval P p * eval_polynomial_direction P v p := by
  simp only [eval_polynomial_direction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  ring

private lemma direction_left_variable (P v) (j : Fin 4) : eval_polynomial_direction P v (X (.inl j)) = 0 := by
  simp [eval_polynomial_direction]

private lemma direction_right_variable (P v) (l₀ : Fin 2 ⊕ Fin 10) : eval_polynomial_direction P v (X (.inr l₀)) = v l₀ := by
  rw [eval_polynomial_direction, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    rw [pderiv_X_of_ne (by simpa [eq_comm] using hl)]
    simp
  · simp

private lemma partial_eq_direction_single (P) (l₀ : Fin 2 ⊕ Fin 10) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval P (pderiv (.inr l₀) p) = eval_polynomial_direction P (Pi.single l₀ 1) p := by
  rw [eval_polynomial_direction, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

private def chart_coordinate_index : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

private lemma chart_direction_quadratic (c : Fin 3) (P v) :
    eval_polynomial_direction P v (chart_polynomials c 0) = 2 * ∑ i, P (.inr (projective_coordinate_variables c i)) * v (projective_coordinate_variables c i) := by
  simp [chart_polynomials, directional_eval_add_2, eval_direction_sub, directional_eval_square, direction_left_variable, direction_right_variable, Fin.sum_univ_three]
  ring

private lemma direction_chart_polynomial (c : Fin 3) (P v) (k : Fin 9) :
    eval_polynomial_direction P v (chart_polynomials c k.succ) = v (.inr k.succ) - v (projective_coordinate_variables c (chart_coordinate_index k)) := by
  fin_cases k <;>
    simp [chart_polynomials, chart_coordinate_index, directional_eval_add_2, eval_direction_sub, directional_eval_one, direction_left_variable, direction_right_variable]

private lemma projective_variable_ne_successor (c i : Fin 3) (k : Fin 9) : projective_coordinate_variables c i ≠ .inr k.succ := by
  fin_cases c <;> fin_cases i <;> simp [projective_coordinate_variables, eq_comm, Fin.succ_ne_zero]

private lemma chart_jacobian_minor_det (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    ((Matrix.of fun i j => aeval P (pderiv (.inr (.inr j)) (chart_polynomials c i))).submatrix Fin.succ Fin.succ).det
      = 1 := by
  rw [← Matrix.det_one (n := Fin 9) (R := ℚ)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, partial_eq_direction_single, direction_chart_polynomial,
    Matrix.one_apply]
  simp [Pi.single_apply, projective_variable_ne_successor]

private lemma chart_first_partial_succ (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (k : Fin 9) :
    aeval P (pderiv (.inr (.inr k.succ)) (chart_polynomials c 0)) = 0 := by
  simp [partial_eq_direction_single, chart_direction_quadratic, projective_variable_ne_successor]

private lemma chosen_coordinate_eq_zero_index (c : Fin 3) : projective_coordinate_variables c c = .inr 0 := by
  fin_cases c <;> rfl

private lemma other_coordinate_ne_zero_index {c i : Fin 3} (h : i ≠ c) : projective_coordinate_variables c i ≠ .inr 0 := by
  fin_cases c <;> fin_cases i <;> simp_all [projective_coordinate_variables]

private lemma chart_first_partial_zero (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    aeval P (pderiv (.inr (.inr 0)) (chart_polynomials c 0)) = 2 * P (.inr (.inr 0)) := by
  rw [partial_eq_direction_single, chart_direction_quadratic, Finset.sum_eq_single c]
  · rw [chosen_coordinate_eq_zero_index, Pi.single_eq_same, mul_one]
  · intro i _ hi
    simp [other_coordinate_ne_zero_index hi]
  · simp

private lemma triple_projective_coordinate (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : triple_relation_coordinates c x x₀ (projective_coordinate_variables c i) = x i := by
  fin_cases c <;> fin_cases i <;> rfl

private def rational_chart_coordinate (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) (j : Fin 3) : ℚ :=
  if j = index_of_mem_image c a then 1 else if j = c then -(x (index_of_mem_image c a) : ℚ) / x c else 0

private def auxiliary_coordinate_vector (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) : Fin 2 ⊕ Fin 10 → ℚ :=
  Sum.elim (fun t => rational_chart_coordinate c x a (index_of_mem_image c t))
    (Fin.cons (rational_chart_coordinate c x a c) fun k => rational_chart_coordinate c x a (chart_coordinate_index k))

private lemma chart_vector_projective_coordinate (c i : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) :
    auxiliary_coordinate_vector c x a (projective_coordinate_variables c i) = rational_chart_coordinate c x a i := by
  fin_cases c <;> fin_cases i <;> rfl

theorem polynomial_index_estimate : rational_coordinate_condition_1 := by
  intro c m x x₀ hm hc
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨auxiliary_coordinate_vector c x, ?_, ?_, ?_, ?_⟩
  · have hm' : (x 0 : ℚ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = m := by
      have h : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = (m : ℤ) := by
        simpa [complex_family_size, dotProduct, Fin.sum_univ_three] using hm
      have h' : ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2 : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by rw [h]
      push_cast at h'
      linear_combination h'
    intro i
    fin_cases c <;> fin_cases i <;>
      simp [chart_polynomials, rational_quadruple, triple_relation_coordinates, projective_coordinate_variables, index_of_mem_image] <;> first | linear_combination hm' | ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ?_]
    · rw [Fin.succAbove_zero, chart_jacobian_minor_det]
      simp only [Matrix.of_apply, chart_first_partial_zero, Sum.elim_inr, Fin.val_zero, pow_zero, one_mul, mul_one,
        add_zero]
      exact mul_ne_zero two_ne_zero hc'
    · simp only [Matrix.of_apply, chart_first_partial_succ, mul_zero, zero_mul]
  · intro s t
    fin_cases c <;> fin_cases s <;> fin_cases t <;> simp [auxiliary_coordinate_vector, rational_chart_coordinate, index_of_mem_image]
  · intro s i
    show eval_polynomial_direction _ (auxiliary_coordinate_vector c x s) (chart_polynomials c i) = 0
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [chart_direction_quadratic]
      simp only [Sum.elim_inr, triple_projective_coordinate, chart_vector_projective_coordinate]
      fin_cases c <;> fin_cases s <;> simp at hc' <;> simp [rational_chart_coordinate, index_of_mem_image, Fin.sum_univ_three] <;>
        field_simp <;> ring
    · rw [direction_chart_polynomial, chart_vector_projective_coordinate]
      simp [auxiliary_coordinate_vector]

end w_arith.PolynomialMeasure_10.subspace_bound_condition
