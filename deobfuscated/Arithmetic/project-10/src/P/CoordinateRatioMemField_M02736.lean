module
public import P.DetDiagonalAddRankOne_M32015

@[expose] public section

namespace w_arith.V.PolynomialFieldExtensions

open MvPolynomial AbcStatement_1

variable {k : ℕ}

noncomputable def parameter_variable_2 (i : Fin (k + 2)) : rational_function_field_over_rat k :=
  indexed_coordinate_polynomial_2 k i / ∏ j, indexed_coordinate_polynomial_2 k j

theorem coordinate_ratio_mem_field (b i : Fin (k + 2)) :
    indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b ∈ (coefficient_field_pair k).exists_chart_for_parameter_fiber b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem chart_fiber_of_coefficient_pair {b : Fin (k + 2)} {q : PrimeSpectrum ((coefficient_field_pair k).exists_chart_for_parameter_fiber b)}
    {y : rational_function_field_over_rat k} (h : y ∈ (coefficient_field_pair k).exists_chart_for_parameter_fiber b) : (coefficient_field_pair k).chart_fiber_condition b q y :=
  ⟨1, fun h1 => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by
    change (1 : rational_function_field_over_rat k) * y ∈ _
    rw [one_mul]; exact h⟩

theorem coefficient_polynomial_mem_chart (b a l : Fin (k + 2)) :
    (∏ i, indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b) * (indexed_coordinate_polynomial_2 k a / indexed_coordinate_polynomial_2 k l) ∈
      (coefficient_field_pair k).exists_chart_for_parameter_fiber b := by
  have hl := indexed_coordinate_polynomial_ne_zero k l
  have hb := indexed_coordinate_polynomial_ne_zero k b
  have h : (∏ i, indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b) * (indexed_coordinate_polynomial_2 k a / indexed_coordinate_polynomial_2 k l) =
      (indexed_coordinate_polynomial_2 k a / indexed_coordinate_polynomial_2 k b) *
        ∏ i ∈ Finset.univ.erase l, indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b)
      (Finset.mem_univ l)]
    field_simp
  rw [h]
  exact mul_mem (coordinate_ratio_mem_field b a) (Subalgebra.prod_mem _ fun i _ => coordinate_ratio_mem_field b i)

theorem mul_mem_chart {b : Fin (k + 2)} {y z : rational_function_field_over_rat k} (h : y * z ∈ (coefficient_field_pair k).exists_chart_for_parameter_fiber b) :
    y ^ 1 * z ∈ (coefficient_field_pair k).exists_chart_for_parameter_fiber b := by
  rwa [pow_one]

theorem mul_inv_div_mem_chart {b : Fin (k + 2)} {y z w : rational_function_field_over_rat k}
    (h : y * (w / z) ∈ (coefficient_field_pair k).exists_chart_for_parameter_fiber b) : y ^ 1 * (z / w)⁻¹ ∈ (coefficient_field_pair k).exists_chart_for_parameter_fiber b := by
  rwa [pow_one, inv_div]

theorem coordinate_ratio_mem_chart_1 (b : Fin (k + 2)) (q : PrimeSpectrum ((coefficient_field_pair k).exists_chart_for_parameter_fiber b)) (a l : Fin (k + 2)) :
    (coefficient_field_pair k).chart_height_condition b q (indexed_coordinate_polynomial_2 k a / indexed_coordinate_polynomial_2 k l) := by
  have hg : ∀ j : Fin (coefficient_field_pair k).r,
      @Eq (rational_function_field_over_rat k) (aeval (fun i => (coefficient_field_pair k).x i / (coefficient_field_pair k).x b) ((coefficient_field_pair k).g j))
        (∏ i, indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b) := by
    intro j
    change aeval (fun i => indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b) (prod_coordinate_variables k) = _
    simp [prod_coordinate_variables]
  refine ⟨div_ne_zero (indexed_coordinate_polynomial_ne_zero k a) (indexed_coordinate_polynomial_ne_zero k l), fun j => ⟨1, ?_, ?_⟩⟩
  · apply chart_fiber_of_coefficient_pair
    rw [hg]
    exact mul_mem_chart (coefficient_polynomial_mem_chart b a l)
  · apply chart_fiber_of_coefficient_pair
    rw [hg]
    exact mul_inv_div_mem_chart (coefficient_polynomial_mem_chart b l a)

noncomputable def coordinate_parameter (o : Fin (k + 2)) : rational_function_field_over_rat k := (coefficient_field_pair k).der_117 (parameter_variable k o)

theorem coordinate_product_formula (o : Fin (k + 2)) :
    coordinate_parameter o = rational_weight_1 k o * indexed_coordinate_polynomial_2 k o / ∏ i, indexed_coordinate_polynomial_2 k i :=
  coordinate_product_regular o

noncomputable def parameter_coordinate (i b o : Fin (k + 2)) : rational_function_field_over_rat k :=
  if o = b then 0 else if o = Fin.last (k + 1) then -(indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b)
    else indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b

theorem coordinate_eq_sum (i b : Fin (k + 2)) :
    parameter_variable_2 i = ∑ o : Fin (k + 2), parameter_coordinate i b o * coordinate_parameter o := by
  have hP : ∏ j, indexed_coordinate_polynomial_2 k j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => indexed_coordinate_polynomial_ne_zero k j
  have hb := indexed_coordinate_polynomial_ne_zero k b
  simp only [coordinate_product_formula, parameter_variable_2, parameter_coordinate]
  have h_loc_5629 : ∀ o : Fin (k + 2), (if o = b then (0 : rational_function_field_over_rat k) else
      if o = Fin.last (k + 1) then -(indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b)
        else indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b) *
        (rational_weight_1 k o * indexed_coordinate_polynomial_2 k o / ∏ j, indexed_coordinate_polynomial_2 k j) =
      -(indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b) * indexed_coordinate_polynomial_2 k o / ∏ j, indexed_coordinate_polynomial_2 k j -
        if o = b then -(indexed_coordinate_polynomial_2 k i / indexed_coordinate_polynomial_2 k b) * indexed_coordinate_polynomial_2 k o /
          ∏ j, indexed_coordinate_polynomial_2 k j else 0 := by
    intro o
    unfold rational_weight_1
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun o _ => h_loc_5629 o, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    if_pos (Finset.mem_univ b), ← Finset.sum_div, ← Finset.mul_sum, sum_indexed_coordinate_eq_zero]
  field_simp
  ring

theorem coordinate_eq_sum_prod (i b : Fin (k + 2)) :
    parameter_variable_2 i / indexed_coordinate_polynomial_2 k b ^ 0 =
      ∑ o : Fin (k + 2), parameter_coordinate i b o * ∏ _e : Fin 1, coordinate_parameter o := by
  rw [pow_zero, div_one, coordinate_eq_sum i b]
  simp

theorem coordinate_regular (i : Fin (k + 2)) :
    (coefficient_field_pair k).is_regular_differential 1 0 (parameter_variable_2 i) := by
  intro b q
  refine ⟨k + 2, parameter_coordinate i b, fun o _ => parameter_variable k o, ?_, ?_, ?_⟩
  · intro o
    apply chart_fiber_of_coefficient_pair
    unfold parameter_coordinate
    split_ifs
    · exact zero_mem _
    · exact neg_mem (coordinate_ratio_mem_field b i)
    · exact coordinate_ratio_mem_field b i
  · intro o _ j
    exact coordinate_ratio_mem_chart_1 b q _ _
  · exact coordinate_eq_sum_prod i b

end w_arith.V.PolynomialFieldExtensions
