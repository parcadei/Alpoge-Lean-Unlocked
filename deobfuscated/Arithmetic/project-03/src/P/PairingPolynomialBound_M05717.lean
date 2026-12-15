module
public import P.AuxiliaryRelationPolynomial_M00268
public import P.Value_M01858
public import P.TotalDegreeXLeOne_M03634

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def pairing_polynomial_degree_bound (N : ℕ) : ℕ :=
  1 + N * (N + 1) ^ (2 * N) * (1 + N * (N * (N + 1) ^ (2 * N))) ^ N

def pairing_size_bound (N : ℕ) : ℕ := 1 + N ^ 2 * (N + 1) ^ N

def cubic_pairing_size_bound (N : ℕ) : ℕ := 1 + N ^ 3 * pairing_size_bound N

def pairing_polynomial_bound_2 (N : ℕ) : ℕ :=
  2 * N ^ 2 * (1 + cubic_pairing_size_bound N + N * (N ^ 2 + 1))

def packing_bound (N : ℕ) : ℕ := N + (N + 2) * (N + 2) + 1

def packing_polynomial_bound_2 (N : ℕ) : ℕ := 3 * ((N + 2) * (N + 2))

def twice_self_mul_succ (d : ℕ) : ℕ := 2 * d * (d + 1)

def packing_polynomial_degree_bound (N : ℕ) : ℕ := ((N * (N - 1) / 2).factorial ^ N) ^ N

def packing_coefficient_bound_2 (N : ℕ) : ℕ :=
  N * twice_self_mul_succ N + 2 * ((N * (N - 1) / 2).factorial ^ N + 1) + twice_self_mul_succ N + 1

def packing_threshold (N : ℕ) : ℕ := twice_self_mul_succ N + N + 3

def packing_count_2 (N : ℕ) : ℕ := N * N + 5 * N

def packing_height_bound (N : ℕ) : ℕ := N ^ 3 * (N + 1) ^ N + N + 1

def packing_search_bound (N : ℕ) : ℕ := 2 * N * (N + 1)

def pairing_polynomial_bound_1 (N : ℕ) : ℕ :=
  3 * (N + 1) + 39 * ((N + 1) * (N + 1) * (N + 1) * (N + 1))

def pairing_bound (N : ℕ) : ℕ := (N + 1) ^ N

def packing_scale_1 (N : ℕ) : ℕ := 3 * N + N * N

def fueter_polya_degree_bound_1 (N : ℕ) : ℕ :=
  N * packing_scale_1 N + N * (4 * packing_scale_1 N)

def packing_index_2 (N a : ℕ) : ℕ := a * (N + 1) + (fueter_polya_degree_bound_1 N + N + 1)

def packing_parameter (N a : ℕ) : ℕ := 2 * polynomial_degree_bound_of_parameters N N N N a * N

def combined_packing_bound (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

def succ_pow_twice_self (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

def packing_threshold_1 (N : ℕ) : ℕ := succ_pow_twice_self N * (1 + N + N * N)

def scaled_packing_bound (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

def packing_size (c N : ℕ) : ℕ := N + packing_threshold_1 N + scaled_packing_bound c N

def packing_coefficient_bound_3 (c N : ℕ) : ℕ := N + N * packing_size c N * (3 * N + 6)

def packing_index_1 (N r : ℕ) : ℕ := 2 * N + r + 1

def residue_count_1 (N p r : ℕ) : ℕ := p * (N * N + 2 * packing_index_1 N r)

def residue_bound_2 (N p r : ℕ) : ℕ := (1 + N) * residue_count_1 N p r + N

def residue_threshold (N p r : ℕ) : ℕ :=
  N * (N + 1) ^ (2 * N) + N * (2 * N * residue_bound_2 N p r)

def scaled_residue_threshold_and_packing_index (N p r : ℕ) : ℕ :=
  p * (N * residue_threshold N p r + 2 * packing_index_1 N r)

def packing_residue_bound (N p b r : ℕ) : ℕ :=
  b * (N * (scaled_residue_threshold_and_packing_index N p r + residue_threshold N p r) + 2 * packing_index_1 N r)

def packing_fiber_bound (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * packing_index_1 N r) + residue_count_1 N p r + residue_bound_2 N p r +
    scaled_residue_threshold_and_packing_index N p r + packing_residue_bound N p b r

def packing_bound_transform (FC : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1))

def nat_function_growth_bound (F : ℕ → ℕ) (N : ℕ) : ℕ := (3 * N + 1) * (F N * (2 * N * N + 1))

def pairing_function (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

def packing_constant (N c₀ : ℕ) : ℕ :=
  (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

def growth_cutoff_2 (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

def composite_parameter_bound_1 (h_loc_15689 F₁ F₂ F₃ c₀ F₄ h_arg_2362 h_arg_2120 : ℕ → ℕ) (h_arg_12715 h_arg_14296 : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := growth_cutoff_2 F₁ (growth_cutoff_2 h_loc_15689 N)
  let M₃ := growth_cutoff_2 F₃ (growth_cutoff_2 F₂ M₁)
  let M₄ := growth_cutoff_2 F₄ M₃
  let M₅ := max M₄ (h_arg_12715 M₄ (c₀ M₃))
  2 * F₂ M₁ + h_arg_12715 M₄ (c₀ M₃) + h_arg_2362 M₅ + (2 * h_arg_2120 M₅ * (a + a' + 1) + 1) +
    h_arg_14296 M₅ (c₀ M₃) * (a + a' + 1)

def fueter_polya_condition_11 : Prop := cone_log_height_growth pairing_polynomial_degree_bound

def fueter_polya_conjecture_13 : Prop :=
  uniform_ideal_growth pairing_polynomial_bound_2

def packing_polynomial_condition_4 : Prop := arithmetic_growth_hypothesis packing_bound

def packing_polynomial_injectivity : Prop := nat_endofunction_condition packing_polynomial_bound_2

def packing_polynomial_surjectivity : Prop :=
  relative_arithmetic_growth packing_polynomial_degree_bound packing_coefficient_bound_2

def packing_polynomial_degree_condition : Prop :=
  degree_growth_condition_3 packing_threshold

def packing_polynomial_classification : Prop := height_growth_condition_1 packing_count_2

def packing_height_growth_condition : Prop := nat_endofunction_growth_condition packing_height_bound

def packing_polynomial_growth_condition : Prop := power_basis_coeff_valuation_lower_bound packing_search_bound

def packing_polynomial_counting_condition : Prop := uniform_norm_growth pairing_polynomial_bound_1

def pairing_polynomial_condition : Prop := exists_extended_coordinates_with_divergence pairing_bound

def quadratic_pairing_condition : Prop :=
  uniform_weighted_nonvanishing fueter_polya_degree_bound_1 (fun _ => 0) packing_index_2

def packing_polynomial_leading_form_condition : Prop := skolem_prime_thresholds packing_parameter (fun _ _ => 0)

def packing_polynomial_coefficient_condition : Prop :=
  ∀ FP ComplexMatrixHypotheses witt_lift_matrix_condition ComplexMatrixIdentities BoundedIntegralSolution : ℕ → ℕ, degree_growth_condition_3 FP → arithmetic_growth_hypothesis ComplexMatrixHypotheses →
    height_growth_condition_1 witt_lift_matrix_condition → nat_endofunction_growth_condition ComplexMatrixIdentities → uniform_ideal_growth BoundedIntegralSolution →
    skolem_bound_1 (IntegralPolynomialHeights.bound FP ComplexMatrixHypotheses witt_lift_matrix_condition ComplexMatrixIdentities BoundedIntegralSolution)

def packing_polynomial_lattice_condition : Prop :=
  ∀ b h : ℕ → ℕ, power_basis_coeff_valuation_lower_bound b → uniform_norm_growth h →
    skolem_zero_bound (combined_packing_bound b h)

def packing_polynomial_range_condition : Prop :=
  ∀ h : ℕ → ℕ, uniform_norm_growth h → skolem_sign_bound fun N => packing_coefficient_bound_3 (h N) N

def packing_polynomial_uniqueness : Prop :=
  ∀ c₀ ComplexMatrixIdentities FP ComplexMatrixHypotheses FS BoundedIntegralSolution : ℕ → ℕ, relative_arithmetic_growth c₀ ComplexMatrixIdentities → nat_endofunction_condition FP →
    uniform_arithmetic_growth_1 ComplexMatrixHypotheses → nat_endofunction_growth_condition FS → uniform_ideal_growth BoundedIntegralSolution →
    relative_skolem_bound c₀ fun N => packing_fiber_bound N (ComplexMatrixIdentities N) (FP N) (ComplexMatrixHypotheses N) (BoundedIntegralSolution N)

def packing_polynomial_reduction : Prop :=
  ∀ b h : ℕ → ℕ, power_basis_coeff_valuation_lower_bound b → uniform_norm_growth h →
    cone_specialization_height_bounds fun N _ => packing_bound_transform h N

def fueter_polya_conjecture_3 : Prop :=
  ∀ h : ℕ → ℕ, uniform_norm_growth h → positivity_threshold_1 (nat_function_growth_bound h)

def packing_polynomial_normal_form : Prop :=
  ∀ h : ℕ → ℕ, uniform_norm_growth h →
    recurrence_bound fun N => pairing_function (N, h N)

def packing_polynomial_bound_1 : Prop := binary_positivity_bound packing_constant

def fueter_polya_hypothesis : Prop :=
  ∀ (h_loc_15689 F₁ F₂ F₃ c₀ F₄ h_arg_2362 h_arg_2120 : ℕ → ℕ) (h_arg_12715 h_arg_14296 : ℕ → ℕ → ℕ),
    cone_log_height_growth h_loc_15689 → skolem_bound_1 F₁ → skolem_zero_bound F₂ →
    skolem_sign_bound F₃ → relative_skolem_bound c₀ F₄ → cone_specialization_height_bounds h_arg_12715 →
    positivity_threshold_1 h_arg_2362 → exists_height_bounded_integer_sextuple → recurrence_bound h_arg_2120 → binary_positivity_bound h_arg_14296 →
    cone_vanishing_and_theta_nonvanishing →
    auxiliary_relation_bound_condition (fun n => 2 * (n + 1))
      (fun N _ a a' => composite_parameter_bound_1 h_loc_15689 F₁ F₂ F₃ c₀ F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296 N a a')

end w_arith.AbelianHeights_1
