module
public import P.CeilingBoundOfFiniteIndex_M13287
public import P.SpecializedPolynomialSystem_M47243
public import P.GraphIdeal_M50687

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.subspace_bound_condition
open MvPolynomial w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel w_arith.PolynomialMeasure_10.Fra_100 w_arith.PolynomialMeasure_10.CoreHypotheses

def index_of_mem_image : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

def projective_coordinate_variables : Fin 3 → Fin 3 → Fin 2 ⊕ Fin 10 :=
  ![![.inr 0, .inl 0, .inl 1], ![.inl 0, .inr 0, .inl 1], ![.inl 0, .inl 1, .inr 0]]

def chart_polynomials (c : Fin 3) : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ :=
  let y : Fin 3 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun i => X (.inr (projective_coordinate_variables c i))
  let w : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun k => X (.inr (.inr k))
  let z : Fin 4 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun j => X (.inl j)
  ![y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - z 0,
    w 1 - y 0 + z 1, w 2 - y 1 + z 2, w 3 - y 2 + z 3,
    w 4 - y 0 - 1, w 5 - y 1 - 1, w 6 - y 2 - 1,
    w 7 - y 0 + z 1 - 1, w 8 - y 1 + z 2 - 1, w 9 - y 2 + z 3 - 1]

def rational_quadruple (m : ℕ) (x₀ : Fin 3 → ℤ) : Fin 4 → ℚ := ![(m : ℚ), x₀ 0, x₀ 1, x₀ 2]

def triple_relation_coordinates (c : Fin 3) (x x₀ : Fin 3 → ℤ) : Fin 2 ⊕ Fin 10 → ℤ :=
  Sum.elim (fun a => x (index_of_mem_image c a))
    ![x c, x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2, x 0 + 1, x 1 + 1, x 2 + 1,
      x 0 - x₀ 0 + 1, x 1 - x₀ 1 + 1, x 2 - x₀ 2 + 1]

def rational_coordinate_condition_1 : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ), complex_family_size x = m → x c ≠ 0 →
  ∃ v, polynomial_direction_condition_2 (chart_polynomials c) (rational_quadruple m x₀) (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v

def local_log_lower_bound : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ) (ρ : ℝ), 0 < m → 1 ≤ ρ → complex_family_size x = m →
  integer_vector_weight_1 x = 1 → (∀ i, |x i| ≤ |x c|) → (∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) →
    ∀ v, polynomial_direction_condition_2 (chart_polynomials c) (rational_quadruple m x₀) (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v →
      ∃ (I : Fin 2 → Fin 2 ⊕ Fin 10) (b : Nat.Primes → Fin 2 → Fin 2 ⊕ Fin 10),
        coordinate_minor (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v I ≠ 0 ∧
        (∀ q, coordinate_minor (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v (b q) ≠ 0) ∧
        Real.log m / 2 - 2 * Real.log ρ - 1 ≤ local_coordinate_weight (rational_quadruple m x₀) (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v I b

def converted_equation_no_integral_solution : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ)
  (y : Fin (2 + 10) → ℤ), ¬ is_integral_solution (specialized_polynomial_system (chart_polynomials c) (rational_quadruple m x₀) H) y

def quotient_dimension_bound : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ), H ≠ 0 →
  ringKrullDim (MvPolynomial (Fin (2 + 10)) ℚ ⧸ Ideal.span (specialized_polynomial_system (chart_polynomials c) (rational_quadruple m x₀) H)) ≤ 1

def precision_index (δ : ℝ) : ℕ := ⌈40 / min δ (1 / 4)⌉₊ + 40

def growth_threshold_2 (G : ℕ → ℕ) (δ : ℝ) : ℕ :=
  ⌈Real.exp ((4 + 4 * G (precision_index δ + 1)) / min δ (1 / 4))⌉₊ +
    ⌈((6 * G (G (precision_index δ) + precision_index δ) + 6 : ℕ) : ℝ) ^ (2 / δ)⌉₊

def polynomial_restriction_condition : Prop := ∀ G : ℕ → ℕ, Num_100 G → linear_ideal_degree_growth_condition G → nat_sequence_growth_condition G → multivariate_degree_condition → rational_coordinate_condition_1 →
  local_log_lower_bound → converted_equation_no_integral_solution → quotient_dimension_bound → finite_family_threshold (growth_threshold_2 G)

def polynomial_coordinate_condition_4 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ, ⌈approximation_scale (growth_threshold_2 G) (1 / (n + 1))⌉₊ ≤ G' n

def polynomial_relation_condition_19 : Prop := ∀ K K' : ℕ → ℕ, (∀ n, K n ≤ K' n) → integer_triple_cardinality_bound K → integer_triple_cardinality_bound K'

def polynomial_restriction_estimate : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → linear_ideal_degree_growth_condition G → nat_sequence_growth_condition G → integer_triple_cardinality_bound G'

theorem restriction_estimate_of_local_bounds (divisors : Pair.is_dedekind_bound) (compact_product_measure_estimate : finite_index_set_condition_1) (degree_height_condition_mono : finite_index_hypothesis_1)
    (etale_solution_of_power_series : finite_family_condition_19) (count : multivariate_degree_condition) (vertical : rational_coordinate_condition_1) (score : local_log_lower_bound)
    (exists_bounded_integral_vectors : converted_equation_no_integral_solution) (jacobian_minor_criterion_1 : quotient_dimension_bound) (integral_coordinate_specialization : polynomial_restriction_condition) (le : polynomial_coordinate_condition_4)
    (mono : polynomial_relation_condition_19) : polynomial_restriction_estimate := fun G G' lift fibre has_100 =>
  mono _ G' (le G G' lift) (ceiling_bound_of_finite_index divisors compact_product_measure_estimate (growth_threshold_2 G)
    (integral_coordinate_specialization G lift.1 fibre has_100 count vertical score exists_bounded_integral_vectors jacobian_minor_criterion_1) degree_height_condition_mono etale_solution_of_power_series)

end w_arith.PolynomialMeasure_10.subspace_bound_condition
