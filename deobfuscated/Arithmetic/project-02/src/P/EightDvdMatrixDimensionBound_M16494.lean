import P.HomogeneousRelationOfDenseMultiples_M42173
import P.PeriodVariationOfDifferentiability_M10455
import P.EvalSmulOfHomogeneousTernary_M79863
import P.ExistsAuxiliaryOfOrbitApproximation_M01556

open ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open NumberFieldPolynomials_2 ArithmeticAnalysis

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

private theorem matrix_dimension_bound_ne_zero (g : ℕ) : matrix_dimension_bound_1 g ≠ 0 := by
  unfold matrix_dimension_bound_1
  positivity

theorem eight_dvd_matrix_dimension_bound (g : ℕ) : 8 ∣ matrix_dimension_bound_1 g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem sequence_bound_ne_zero (e : ℕ → ℕ) (g : ℕ) : sequence_bound_1 e g ≠ 0 :=
  mul_ne_zero (matrix_dimension_bound_ne_zero g) (Nat.factorial_ne_zero _)

theorem uniform_degree_of_sequence_dvd (h : degree_coefficient_bounds e C) {g M : ℕ} (hM : M ≠ 0) (hd : sequence_bound_1 e g ∣ M) :
    period_log_height_discriminant_bound g M (uniform_degree_bound_2 e C g M) :=
  field_bound_of_factorial_dvd h mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds
    (arithmetic_system_of_density mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (eight_dvd_matrix_dimension_bound g)))
    ((reduced_period_matrix_domain g).matrix_condition_of_reduction_domain finite_matrix_principle_2 finite_matrix_principle_1 (matrix_dimension_bound_ne_zero g)) hM hd
    ((reduced_period_matrix_domain g).field_polynomial_complexity_bound finite_matrix_principle_2 finite_matrix_principle_1 exists_congruent_automorphic_nonzero derivation_tuple_condition_holds finite_matrix_estimate_holds (by
      positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (eight_dvd_matrix_dimension_bound g)) ((dvd_mul_right _ _).trans hd))

theorem polynomial_growth_of_coeff_bounds (h : degree_coefficient_bounds e C) : polynomial_growth_bounds_compatible (sequence_bound_1 e) (degree_growth_bound_8 e C) :=
  fun g =>
  ⟨sequence_bound_ne_zero e g, (eight_dvd_matrix_dimension_bound g).mul_right _,
    uniform_degree_of_sequence_dvd h (sequence_bound_ne_zero e g) dvd_rfl⟩

private theorem computable_dimension_and_degree_bounds :
    Computable matrix_dimension_bound_1 ∧ Computable fun g => genus_level_degree_bound g (matrix_dimension_bound_1 g) :=
  have h : Computable matrix_dimension_bound_1 := by
    unfold matrix_dimension_bound_1
    fun_prop
  ⟨h, computable_genus_degree_bound.comp .id h⟩

theorem computable_finite_sequence_bound (he : Computable e) : Computable (polynomial_complexity_bound_7 e) := by
  have h := (NumberFieldPolynomials_6.computable_field_bound_of_components he).comp
    ((computable_matrix_entries computable_genus_degree_bound).2.comp
      (Computable.id.pair computable_dimension_and_degree_bounds.1))
  unfold polynomial_complexity_bound_7
  simpa only [id] using h

theorem computable_sequence_bound (he : Computable e) : Computable (sequence_bound_1 e) := by
  have ⟨h₁, h₂⟩ := computable_dimension_and_degree_bounds
  have h₃ := (computable_matrix_entries computable_genus_degree_bound).1.comp (Computable.id.pair h₁)
  have h := IntegerArithmetic_1.computable_mul_3 h₁ (IntegerArithmetic_1.computable_factorial_2
    (IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_pointwise_add_2 (computable_finite_sequence_bound he)
    (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 h₃
      (IntegerArithmetic_1.computable_pointwise_pow h₁ (IntegerArithmetic_1.computable_mul_3 (.const 2) .id))) h₂))
      h₂))
  unfold sequence_bound_1 residue_degree_eq_finrank_of_surjective
  simpa only [id, polynomial_complexity_bound_7] using h

theorem computable_degree_growth_bound_1 (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (degree_growth_bound_8 e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => polynomial_complexity_bound_7 e x.1 := (computable_finite_sequence_bound he).comp .fst
  have h₂ : Computable fun g =>
    cone_polynomial_complexity_bound (three_parameter_matrix_size_bound g (sequence_bound_1 e g) (4 * (g + 1).factorial)) :=
    computable_polynomial_complexity.comp (computable_matrix_size_bound_1 .id (computable_sequence_bound he) (by fun_prop))
  exact IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_mul_3
    (IntegerArithmetic_1.computable_mul_3 h₁ (IntegerArithmetic_1.computable_pointwise_add_2 (h₂.comp .fst)
    (.const 1))) .snd)
    (IntegerArithmetic_1.computable_list_sum (IntegerArithmetic_1.computable_list_map_2
      (IntegerArithmetic_1.computable_list_range h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end NumberFieldEmbeddings_1
