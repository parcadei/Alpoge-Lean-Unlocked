module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

theorem multivariate_estimate_of_group_bound (hN : arithmetic_size_condition) (hP : finite_support_of_unit_power_products) (hU : polynomial_uniformity_of_abc_and_size)
    (hB : polynomial_size_of_uniformity) (hV : number_field_coordinate_condition) (hC : lattice_solution_set_closure)
    (hA : torus_zero_set_condition_of_coordinate_bounds) : number_field_auxiliary_condition :=
  fun h_arg_6830 => hA hV (hB hP (hU h_arg_6830 hN)) hC

theorem polynomial_bound_of_height_condition (A : ℕ → ℕ → ℕ) (hV : number_field_coordinate_condition)
    (hU : bivariate_bound_spec A) (hA : polynomial_degree_bound_26 A) : binary_auxiliary_bound A :=
  fun h_arg_6830 => hA hV (hU h_arg_6830)

theorem polynomial_bound_of_auxiliary_estimates_1 (A : ℕ → ℕ) (h_le_66 : number_field_mv_polynomial_degree_condition) (hCF : number_field_mv_polynomial_height_condition)
    (h_ne_zero_522 : arithmetic_dimension_condition) (h_loc_14038 : polynomial_condition_over_number_fields) (hV : number_field_coordinate_condition)
    (h_loc_9518 : arithmetic_complexity_condition A) (h_loc_6854 : multivariate_form_condition) (h_loc_3017 : elimination_of_growth_and_form_conditions A)
    (hAs : linear_system_bound_of_elimination A) : unary_auxiliary_bound A :=
  fun int_109 => hAs (h_loc_3017 (h_ne_zero_522 h_le_66 hCF) h_loc_14038 hV (h_loc_9518 int_109) h_loc_6854) (h_ne_zero_522 h_le_66 hCF)

theorem uniform_polynomial_bound_19 (h_le_66 : number_field_mv_polynomial_degree_condition) (hCF : number_field_mv_polynomial_height_condition)
    (h_ne_zero_522 : arithmetic_dimension_condition) (h_loc_14038 : polynomial_condition_over_number_fields) (hV : number_field_coordinate_condition)
    (h_loc_9518 : ∀ A, arithmetic_complexity_condition A) (h_loc_6854 : multivariate_form_condition) (h_loc_3017 : ∀ A, elimination_of_growth_and_form_conditions A)
    (hAs : ∀ A, linear_system_bound_of_elimination A) : uniform_auxiliary_condition := by
  intro int_109
  choose A hA using int_109
  exact ⟨linear_system_bound A, polynomial_bound_of_auxiliary_estimates_1 A h_le_66 hCF h_ne_zero_522 h_loc_14038 hV (h_loc_9518 A) h_loc_6854 (h_loc_3017 A)
    (hAs A) hA⟩

theorem effective_polynomial_bound_1 (h_le_66 : number_field_mv_polynomial_degree_condition) (hCF : number_field_mv_polynomial_height_condition)
    (h_ne_zero_522 : arithmetic_dimension_condition) (h_loc_14038 : polynomial_condition_over_number_fields) (hV : number_field_coordinate_condition)
    (h_loc_9518 : ∀ A, arithmetic_complexity_condition A) (h_loc_6854 : multivariate_form_condition) (h_loc_3017 : ∀ A, elimination_of_growth_and_form_conditions A)
    (hAs : ∀ A, linear_system_bound_of_elimination A) (hS : number_field_sampling_condition) (hBC : uniform_polynomial_bound_16) :
    number_field_polynomial_condition_100 := by
  rintro ⟨A, h_loc_13737, hA⟩
  exact hS (fun x => linear_system_bound A x.1 x.2.1 x.2.2.1 x.2.2.2) (hBC A h_loc_13737)
    (polynomial_bound_of_auxiliary_estimates_1 A h_le_66 hCF h_ne_zero_522 h_loc_14038 hV (h_loc_9518 A) h_loc_6854 (h_loc_3017 A) (hAs A) hA)

theorem polynomial_criterion_of_weight_bound (hN : arithmetic_size_condition) (hP : finite_support_of_unit_power_products) (hU : polynomial_uniformity_of_abc_and_size)
    (hB : polynomial_size_of_uniformity) (hV : number_field_coordinate_condition) (hC : lattice_solution_set_closure)
    (hA : torus_zero_set_condition_of_coordinate_bounds) (h_loc_6093 : lattice_function_algebra_laws) (hW : uniform_number_field_bound_condition) :
    number_field_polynomial_criterion_38 := by
  intro h_arg_6830 K _ _ N k m B A G valuation_test_element
  have hE := multivariate_estimate_of_group_bound hN hP hU hB hV hC hA h_arg_6830
  have h_loc_4613 : {n : Fin k → ℤ | ∀ l, MvPolynomial.eval (fun x => matrix_power_product B A n x.1 x.2) (G l) = 0}
      = ⋂ l, {n | MvPolynomial.eval (fun x => matrix_power_product B A n x.1 x.2) (G l) = 0} := by
    ext n
    simp
  rw [h_loc_4613]
  refine hC.2.2 k (Fin m) _ fun l => ?_
  obtain ⟨r, a, β, h⟩ := hW h_loc_6093 K N k B A valuation_test_element (G l)
  have hl : {n : Fin k → ℤ | MvPolynomial.eval (fun x => matrix_power_product B A n x.1 x.2) (G l) = 0}
      = {n | torus_fourier_sum a β n = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, h n]
  rw [hl]
  exact hE K r k a β

end w_arith.Roth_1.Subspace_1
