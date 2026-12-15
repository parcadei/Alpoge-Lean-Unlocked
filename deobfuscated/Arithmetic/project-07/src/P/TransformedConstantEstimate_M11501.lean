module
public import P.NumberFieldTowerCondition_M35896

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.admissible_support_index

theorem transformed_constant_estimate (hQ : quadruple_weight_union_bound_and_swap) (hD : point_satisfies_system) (hC : absolute_value_measure_condition) (hS : weighted_quadruple_bound)
    (hT : quartic_relation_sum_bound_fin_four) (hU : finite_tuple_condition) (C : ℝ → ℝ) (hP : real_bound_condition_1 C) :
    real_function_bound_condition (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  intro ε hε n a hn
  set m := lattice_coefficient_functional 4 n a ^ 2
  have hm : 0 ≤ m := sq_nonneg _
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have hS' := hS C hP ε hε n a hn
  have hT' := hT C hP ε hε n a hn
  have hU' := hU C hP ε hε n a hn
  have hD' := hD 4 n a
  have hmono := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₄) (x₁ + x₂) (x₁ - x₃))))) a).1 (by
        intro x₁ x₂ x₃ x₄ h
        rcases hC 4 x₁ x₂ x₃ x₄ h with h' | h' | h' | h' <;> tauto)
  have e1 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)))) a).2.1
  have e2 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ + x₂) (x₁ - x₃) (x₁ - x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₄) (x₁ + x₂) (x₁ - x₃))) a).2.1
  have spe_100 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₃) (x₁ + x₂) (x₁ - x₄))
    (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ integral_vector_relation (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a).2.1
  have h3 : 3 * m ≤ 3 * ((n : ℝ) ^ ε * m) := by nlinarith
  unfold lattice_weight_sum
  nlinarith [hmono, e1, e2, spe_100, hS', hT', hU', hD', h3]

end w_arith.PolynomialMeasure_10.admissible_support_index
