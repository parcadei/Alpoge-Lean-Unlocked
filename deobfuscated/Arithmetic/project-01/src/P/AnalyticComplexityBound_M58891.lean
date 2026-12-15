import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.SmoothHomogeneousPresentation_M77948

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace residue_matrix_condition_6.M.ModularMatrixPolynomials

open MvPolynomial residue_matrix_condition_6 residue_matrix_condition_6.M Finset

section
variable (k : Type) [CommRing k]

theorem raising_derivation_variable (i : Fin 5) : e k (X i) = ![0, 0, weierstrass_aux_coordinates k ^ 2 - weierstrass_coordinates_1 k, 4 * (weierstrass_aux_coordinates k * weierstrass_coordinates_1 k - weierstrass_index_2 k),
    6 * (weierstrass_aux_coordinates k * weierstrass_index_2 k - weierstrass_coordinates_1 k ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, Pi.single_apply]

theorem weight_derivation_variable (i : Fin 5) : h k (X i) = ![0, 0, 2 * weierstrass_aux_coordinates k, 4 * weierstrass_coordinates_1 k, 6 * weierstrass_index_2 k] i := by
  fin_cases i <;> simp [h, pderiv_X, Pi.single_apply]

theorem coordinate_derivation_variable (i : Fin 5) : admissible_weight_valuation_bound_1 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [admissible_weight_valuation_bound_1, pderiv_X, Pi.single_apply]

theorem raising_derivation_var (i : Fin 5) : e k (X i) = ![0, 0, X 2 ^ 2 - X 3, 4 * (X 2 * X 3 - X 4),
    6 * (X 2 * X 4 - X 3 ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2]

theorem weight_derivation_var (i : Fin 5) : h k (X i) = ![0, 0, 2 * X 2, 4 * X 3, 6 * X 4] i := by
  fin_cases i <;> simp [h, pderiv_X, weierstrass_aux_coordinates, weierstrass_coordinates_1, weierstrass_index_2]

theorem lowering_derivation_var (i : Fin 5) : admissible_weight_valuation_bound_1 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [admissible_weight_valuation_bound_1, pderiv_X]

theorem derivation_variable (i : Fin 5) : D k (X i) = ![1, -(2 * X 1 ^ 2 * (2 * X 0 - 1)),
    X 1 * (X 2 ^ 2 - X 3) + X 1 * X 0 * (X 0 - 1), X 1 * (4 * (X 2 * X 3 - X 4)),
    X 1 * (6 * (X 2 * X 4 - X 3 ^ 2))] i := by
  fin_cases i
  · exact weierstrass_coordinate_deriv_eq_one k
  · exact derivative_weierstrass_index k
  · exact derivation_polynomial_of_coordinate_one k
  · exact deriv_weierstrass_coordinate k
  · exact deriv_weierstrass_index k

theorem derivation_of_nat_eq_zero_1 (δ : Derivation k (analytic_parameter_space_1 k) (analytic_parameter_space_1 k)) (n : ℕ) [n.AtLeastTwo] :
    δ (OfNat.ofNat n : analytic_parameter_space_1 k) = 0 := by
  rw [← Nat.cast_ofNat (R := analytic_parameter_space_1 k)]
  exact δ.map_natCast _

theorem valuation_bound_mapped_linear_sum (δ : Derivation k (analytic_parameter_space_1 k) (analytic_parameter_space_1 k)) : δ 2 = 0 := derivation_of_nat_eq_zero_1 k δ 2
theorem analytic_complexity_bound (δ : Derivation k (analytic_parameter_space_1 k) (analytic_parameter_space_1 k)) : δ 4 = 0 := derivation_of_nat_eq_zero_1 k δ 4
theorem derivation_six_eq_zero (δ : Derivation k (analytic_parameter_space_1 k) (analytic_parameter_space_1 k)) : δ 6 = 0 := derivation_of_nat_eq_zero_1 k δ 6

end

noncomputable def indexed_three_by_three_matrix (i : ℕ) : Matrix (Fin 3) (Fin 3) (analytic_parameter_space_1 ℚ) := (ternary_matrix ℚ).map ((D ℚ)^[i])

theorem matrix_derivation_mul (P Q : Matrix (Fin 3) (Fin 3) (analytic_parameter_space_1 ℚ)) :
    (P * Q).map (D ℚ) = P.map (D ℚ) * Q + P * Q.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_derivation_sum (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Matrix (Fin 3) (Fin 3) (analytic_parameter_space_1 ℚ)) :
    (∑ x ∈ s, F x).map (D ℚ) = ∑ x ∈ s, (F x).map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp [Matrix.sum_apply, map_sum]

theorem matrix_derivation_nsmul (c : ℕ) (P : Matrix (Fin 3) (Fin 3) (analytic_parameter_space_1 ℚ)) :
    (c • P).map (D ℚ) = c • P.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]

theorem matrix_derivation_polynomial_matrix (i : ℕ) : (indexed_three_by_three_matrix i).map (D ℚ) = indexed_three_by_three_matrix (i + 1) := by
  refine Matrix.ext fun m k => ?_
  simp only [indexed_three_by_three_matrix, Matrix.map_apply, Function.iterate_succ_apply']

theorem iterated_connection_matrix_expansion (n : ℕ) :
    iterated_connection_matrix (n + 1) = ∑ weighted_polynomial_degree ∈ antidiagonal n, n.choose weighted_polynomial_degree.1 • (indexed_three_by_three_matrix weighted_polynomial_degree.1 * iterated_connection_matrix weighted_polynomial_degree.2) := by
  induction n with
  | zero =>
    refine Matrix.ext fun m k => ?_
    simp [iterated_connection_matrix, indexed_three_by_three_matrix, Matrix.one_apply, apply_ite (D ℚ)]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => indexed_three_by_three_matrix i * iterated_connection_matrix j) n]
    show (iterated_connection_matrix (n + 1)).map (D ℚ) + iterated_connection_matrix (n + 1) * ternary_matrix ℚ = _
    rw [ih, matrix_derivation_sum, Finset.sum_mul]
    simp only [matrix_derivation_nsmul, matrix_derivation_mul, matrix_derivation_polynomial_matrix, smul_mul_assoc, iterated_connection_matrix]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun weighted_polynomial_degree hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [mul_add, smul_add, Matrix.mul_assoc]
    abel

theorem inv_factorial_mul_choose (i j : ℕ) : ((i + j).factorial : ℚ)⁻¹ * ((i + j).choose i : ℚ) =
    (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  have h0 := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h0
  have h := congrArg (fun t : ℕ => (t : ℚ)) h0
  push_cast at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem term (i j : ℕ) (x y : analytic_parameter_space_1 ℚ) :
    ((i + j).factorial : ℚ)⁻¹ • ((i + j).choose i • (x * y)) =
      ((i.factorial : ℚ)⁻¹ • x) * ((j.factorial : ℚ)⁻¹ • y) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm, inv_factorial_mul_choose]

theorem inverse_factorial_succ_mul (n : ℕ) (z : analytic_parameter_space_1 ℚ) :
    (((n + 1).factorial : ℚ)⁻¹ • z) * ((n : analytic_parameter_space_1 ℚ) + 1) = ((n.factorial : ℚ)⁻¹) • z := by
  rw [show ((n : analytic_parameter_space_1 ℚ) + 1) = algebraMap ℚ (analytic_parameter_space_1 ℚ) (n + 1) by simp, mul_comm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem vector_field_derivation_commutator (k : Fin 3) (x : analytic_parameter_space_1 ℚ) :
    V ℚ k (D ℚ x) = D ℚ (V ℚ k x) + ∑ p : Fin 3, ternary_matrix ℚ p k * V ℚ p x := by
  have ha : D ℚ (e ℚ x) - e ℚ (D ℚ x) = weierstrass_coordinate_data ℚ * h ℚ x := by
    have key : ⁅D ℚ, e ℚ⁆ = weierstrass_coordinate_data ℚ • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [raising_derivation_var, weight_derivation_var, lowering_derivation_var, derivation_variable, valuation_bound_mapped_linear_sum, analytic_complexity_bound, derivation_six_eq_zero, weierstrass_coordinate_data, weierstrass_index_1, weierstrass_coordinates, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hb : D ℚ (h ℚ x) - h ℚ (D ℚ x) = -2 * weierstrass_index_1 ℚ * e ℚ x + 2 * weierstrass_coordinate_data ℚ * admissible_weight_valuation_bound_1 ℚ x := by
    have key : ⁅D ℚ, h ℚ⁆ = (-2 * weierstrass_index_1 ℚ) • e ℚ + (2 * weierstrass_coordinate_data ℚ) • admissible_weight_valuation_bound_1 ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [raising_derivation_var, weight_derivation_var, lowering_derivation_var, derivation_variable, valuation_bound_mapped_linear_sum, analytic_complexity_bound, derivation_six_eq_zero, weierstrass_coordinate_data, weierstrass_index_1, weierstrass_coordinates, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hc : D ℚ (admissible_weight_valuation_bound_1 ℚ x) - admissible_weight_valuation_bound_1 ℚ (D ℚ x) = -(weierstrass_index_1 ℚ * h ℚ x) := by
    have key : ⁅D ℚ, admissible_weight_valuation_bound_1 ℚ⁆ = (-(weierstrass_index_1 ℚ)) • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [raising_derivation_var, weight_derivation_var, lowering_derivation_var, derivation_variable, valuation_bound_mapped_linear_sum, analytic_complexity_bound, derivation_six_eq_zero, weierstrass_coordinate_data, weierstrass_index_1, weierstrass_coordinates, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  fin_cases k <;> simp [V, ternary_matrix, ternary_matrix_1, Fin.sum_univ_three]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination -hc

theorem iterated_derivative_connection_expansion (b : analytic_parameter_space_1 ℚ) (n : ℕ) : ∀ k : Fin 3, V ℚ k ((D ℚ)^[n] b) =
    ∑ m : Fin 3, ∑ weighted_polynomial_degree ∈ antidiagonal n,
      n.choose weighted_polynomial_degree.1 • (iterated_connection_matrix weighted_polynomial_degree.1 m k * (D ℚ)^[weighted_polynomial_degree.2] (V ℚ m b)) := by
  induction n with
  | zero =>
    intro k
    simp [iterated_connection_matrix, Matrix.one_apply]
  | succ n ih =>
    intro k
    have hp : ∀ m : Fin 3, ∑ weighted_polynomial_degree ∈ antidiagonal (n + 1),
        (n + 1).choose weighted_polynomial_degree.1 • (iterated_connection_matrix weighted_polynomial_degree.1 m k * (D ℚ)^[weighted_polynomial_degree.2] (V ℚ m b)) =
        ∑ weighted_polynomial_degree ∈ antidiagonal n, n.choose weighted_polynomial_degree.1 • (iterated_connection_matrix weighted_polynomial_degree.1 m k * (D ℚ)^[weighted_polynomial_degree.2 + 1] (V ℚ m b)) +
        ∑ weighted_polynomial_degree ∈ antidiagonal n, n.choose weighted_polynomial_degree.2 • (iterated_connection_matrix (weighted_polynomial_degree.1 + 1) m k * (D ℚ)^[weighted_polynomial_degree.2] (V ℚ m b)) :=
      fun m => sum_antidiagonal_choose_succ_nsmul
        (fun i j => iterated_connection_matrix i m k * (D ℚ)^[j] (V ℚ m b)) n
    rw [Finset.sum_congr rfl fun m _ => hp m, Function.iterate_succ_apply', vector_field_derivation_commutator, ih]
    simp only [ih, Fin.sum_univ_three, map_add, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun weighted_polynomial_degree hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [iterated_connection_matrix, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Function.iterate_succ_apply', nsmul_eq_mul]
    ring

end residue_matrix_condition_6.M.ModularMatrixPolynomials

namespace residue_matrix_condition_6.M

open MvPolynomial residue_matrix_condition_6 Finset residue_matrix_condition_6.M.ModularMatrixPolynomials

theorem analytic_independence_of_matrix_data : analytic_independence_hypothesis := by
  intro k _ b
  have key : ⁅D k, e k⁆ = weierstrass_coordinate_data k • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [raising_derivation_var, weight_derivation_var, lowering_derivation_var, derivation_variable, valuation_bound_mapped_linear_sum, analytic_complexity_bound, derivation_six_eq_zero, weierstrass_coordinate_data, weierstrass_index_1, weierstrass_coordinates, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem analytic_linear_independence_1 : lifted_coordinate_equivariance_up_to_scalar := by
  intro k _ b
  have key : ⁅D k, h k⁆ = (-2 * weierstrass_index_1 k) • e k + (2 * weierstrass_coordinate_data k) • admissible_weight_valuation_bound_1 k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [raising_derivation_var, weight_derivation_var, lowering_derivation_var, derivation_variable, valuation_bound_mapped_linear_sum, analytic_complexity_bound, derivation_six_eq_zero, weierstrass_coordinate_data, weierstrass_index_1, weierstrass_coordinates, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem finite_index_polynomial_condition : rational_coordinates_det_ne_zero := by
  intro k _ b
  have key : ⁅D k, admissible_weight_valuation_bound_1 k⁆ = (-(weierstrass_index_1 k)) • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [raising_derivation_var, weight_derivation_var, lowering_derivation_var, derivation_variable, valuation_bound_mapped_linear_sum, analytic_complexity_bound, derivation_six_eq_zero, weierstrass_coordinate_data, weierstrass_index_1, weierstrass_coordinates, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem analytic_linear_independence_2 : analytic_span_condition_2 := by
  intro k _
  simp only [analytic_parameter_matrix, V, triple_index_map_2, Matrix.det_fin_three, Matrix.of_apply]
  simp [raising_derivation_variable, weight_derivation_variable, coordinate_derivation_variable, real_regularity_at]
  ring

theorem finite_coordinate_identity : lifted_coordinate_det_and_transformation := by
  intro k _
  have hl := weierstrass_coordinate_deriv_eq_one k
  have ha := derivative_weierstrass_index k
  simp only [tendsto_inv_pow_at_top_zero, map_sub, Derivation.leibniz, smul_eq_mul, hl, ha]
  have h2 : D k (2 : analytic_parameter_space_1 k) = 0 := by
    have := (D k).map_natCast 2
    simpa using this
  have h1 : D k (1 : analytic_parameter_space_1 k) = 0 := (D k).map_one_eq_zero
  rw [h2, h1]
  ring

theorem connection_polynomial_relation : intermediate_field_polynomial_condition_77 := by
  unfold intermediate_field_polynomial_condition_77
  refine Matrix.ext fun m k => PowerSeries.ext fun j => ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, subspace_weight, Matrix.of_apply, transform_power_series,
    PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_add, map_sum,
    PowerSeries.coeff_mul_C, iterated_connection_matrix]
  rw [inverse_factorial_succ_mul]
  simp only [Derivation.map_smul, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, smul_add,
    Finset.smul_sum, smul_mul_assoc]

theorem parameter_field_identity : intermediate_field_polynomial_bound_2 := by
  unfold intermediate_field_polynomial_bound_2
  refine Matrix.ext fun m k => PowerSeries.ext fun n => ?_
  rw [Matrix.map_apply, PowerSeries.coeff_derivative, Matrix.mul_apply, map_sum]
  simp only [subspace_weight, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul, coordinate_power_series_1,
    Matrix.map_apply]
  rw [inverse_factorial_succ_mul, iterated_connection_matrix_expansion]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, indexed_three_by_three_matrix,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun weighted_polynomial_degree hij => ?_
  obtain ⟨i, j⟩ := weighted_polynomial_degree
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem finite_connection_identity : field_generation_condition_4 := by
  intro k b
  refine PowerSeries.ext fun n => ?_
  simp only [transform_power_series, coordinate_power_series_1, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul, subspace_weight,
    Matrix.of_apply, Derivation.map_smul]
  rw [iterated_derivative_connection_expansion b n k]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun weighted_polynomial_degree hij => ?_
  obtain ⟨i, j⟩ := weighted_polynomial_degree
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem iterated_connection_relation : field_relation_condition_2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [subspace_weight, iterated_connection_matrix]
  · simp [subspace_weight, iterated_connection_matrix, ternary_matrix, ternary_matrix_1]
  · simp [subspace_weight, iterated_connection_matrix, ternary_matrix, ternary_matrix_1, Matrix.mul_apply, Fin.sum_univ_three]
    rw [MvPolynomial.smul_eq_C_mul]
    have : (C (2⁻¹ : ℚ) : analytic_parameter_space_1 ℚ) * 2 = 1 := by
      rw [show (2 : analytic_parameter_space_1 ℚ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    linear_combination (weierstrass_index_1 ℚ ^ 2) * this

theorem free_graded_generators : FreeGradedGenerators :=
  ⟨analytic_independence_of_matrix_data, analytic_linear_independence_1, finite_index_polynomial_condition, analytic_linear_independence_2, finite_coordinate_identity, connection_polynomial_relation, parameter_field_identity, finite_connection_identity,
    iterated_connection_relation⟩

end residue_matrix_condition_6.M
