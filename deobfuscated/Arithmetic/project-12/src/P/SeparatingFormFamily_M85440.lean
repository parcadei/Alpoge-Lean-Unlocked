import P.Cone_M20795

noncomputable section
namespace w_arith.PlaneOctic_1
open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

def fueter_polya_assertion : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), system_label_condition s →
  (field_tower_principle_1 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * four_term_height s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def PolynomialEliminationData : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (system_label_condition fun i => c i * x i ^ N) → HeightLe_1 28 N c x

def wit_100 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  prime_matrix_condition_of_siegel_geometry k L ≤ 1 → field_algebra_condition_11 k L

def number_field_condition_12 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  FiniteDimensional k (joint_arithmetic_bounds k L)

def admissible_quadruple_of_field_tower : Prop := ∀ (K : Type) [Field K] (u : Fin 4 → K), field_tower_principle_1 u → admissible_quadruple u

def field_tower_of_admissible_sum_zero : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K), ∑ i, u i = 0 →
  admissible_quadruple u → field_tower_principle_1 u

def number_field_integrality_condition_28 : Prop := matrix_row_condition → field_tower_of_admissible_sum_zero

def polynomial_relation_condition_1 : Prop := ∀ (F : Type) [Field F] [CharZero F],
  {u : Fin 4 → F | u 3 = -32 ∧ ∑ i, u i = 0 ∧ four_term_expression u = 0 ∧ u ∉ exists_bounded_integral_realization '' cubic_coeff_nonneg F}.Finite

def number_field_height_bound_condition : Prop := matrix_row_condition → Birational_1 → polynomial_relation_condition_1

def quadratic_decomposition_property : Prop := fueter_polya_assertion → admissible_quadruple_of_field_tower → four_term_equation_condition

def local_valuation_condition_10 : Prop := four_term_equation_condition → polynomial_relation_condition_1 → four_term_solution_condition

def four_term_condition_of_octic_finiteness : Prop := four_term_equation_condition → polynomial_relation_condition_1 → four_term_equation_condition_3

def dedekind_height_condition_40 : Prop := PolynomialEliminationData → OffLines_1

def SeparatingFormFamily : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : Polynomial k), Squarefree f →
  0 < f.natDegree → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (t y : L), IsCurveFunctionField k L ∧ polynomial_point_condition f t y

def number_field_height_condition_3 : Prop := matrix_row_condition → SeparatingFormFamily → four_term_equation_1

def field_place_condition (k : Type) [Field k] : Prop := ∀ (L : Type) [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  IsCurveFunctionField k L → prime_matrix_condition_of_siegel_geometry k L ≤ 1 → four_term_relation k a → (system_label_condition fun i => a i ^ N) → admissible_quadruple fun i => a i ^ N

def number_field_height_condition_1 : Prop := distance_configuration_condition.field_tower_condition_for_lifted_quadruple → admissible_quadruple_of_field_tower → field_place_condition ℂ

def differential_valuation_condition : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], field_place_condition k

def local_equation_condition_1 : Prop := wit_100 → is_local_equation_pair → SeparatingFormFamily → field_place_condition ℂ → differential_valuation_condition

def boundary_weight_condition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (P : L × L) (τ : L) (c : k)
  (m n : ℕ), IsCurveFunctionField k L → P ∈ cubic_coeff_nonneg L → Transcendental k P.1 → c ≠ 0 → 0 < m → 2 * m < n →
    τ ^ n = c • (P.1 + 1) ^ m → 2 ≤ prime_matrix_condition_of_siegel_geometry k L

def dedekind_uniform_condition_2 : Prop := number_field_condition_12 → boundary_weight_condition

def number_field_relation_condition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  IsCurveFunctionField k L → prime_matrix_condition_of_siegel_geometry k L ≤ 1 → four_term_relation k a → ∑ i, a i ^ N = 0 → (admissible_quadruple fun i => a i ^ N) →
    N = 8 ∧ ∀ i j, i ≠ j → Transcendental k (a i / a j)

def number_field_condition_30 : Prop := matrix_row_condition → Birational_1 → boundary_weight_condition → number_field_relation_condition

def RelatedMatrixImages : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L),
  (field_tower_principle_1 fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8)) →
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ four_term_equation δ β γ (a ∘ conjugate_dual_list_criterion j)

def cone_eq_four_coordinate_locus : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (ζ η : k) (a : Fin 4 → L),
  four_term_relation k a → four_coordinate_relation ζ η a → con_100 k a = {x | four_coordinate_relation ζ η x}

def cone_eq_four_term_locus : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (δ β γ : k)
  (a : Fin 4 → L), δ ^ 2 = -2 → β ^ 8 = 4 → γ ^ 8 = 4 → four_term_relation k a → four_term_equation δ β γ a →
    con_100 k a = {x | four_term_equation δ β γ x}

def exists_curve_function_field_octic_relation : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (δ β γ : k), δ ^ 2 = -2 → β ^ 8 = 4 →
  γ ^ 8 = 4 → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), IsCurveFunctionField k L ∧ prime_matrix_condition_of_siegel_geometry k L = 1 ∧
    four_term_relation k a ∧ four_term_equation δ β γ a ∧ ∑ i, a i ^ 8 = 0

def number_field_descent_condition_20 : Prop := is_local_equation_pair → SeparatingFormFamily → exists_curve_function_field_octic_relation

def four_term_condition : Prop := differential_valuation_condition → number_field_relation_condition → field_tower_of_admissible_sum_zero → RelatedMatrixImages → cone_eq_four_coordinate_locus → cone_eq_four_term_locus → exists_curve_function_field_octic_relation → four_term_equation_condition_2

end w_arith.PlaneOctic_1
