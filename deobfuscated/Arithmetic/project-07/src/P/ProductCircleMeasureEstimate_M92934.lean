module
public import P.TorusFourierSum_M54818

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
open w_arith.PolynomialMeasure_10 w_arith.PolynomialMeasure_10.admissible_support_index

namespace product_circle_measure_bound

private def grid_coefficient : Fin 4 → ℤ := Pi.single 0 1

private def integer_quadruple_character : (Fin 4 → ℤ) → ℂ := fun x => if x = grid_coefficient then 1 else 0

private lemma grid_coefficient_mem_box : grid_coefficient ∈ integer_box 4 1 := by
  simp [integer_box, complex_family_size, grid_coefficient, dotProduct, Fin.sum_univ_four, Fintype.mem_piFinset, Fin.forall_fin_succ,
    Pi.single_apply]

private lemma unit_coefficient_norm : lattice_coefficient_functional 4 1 integer_quadruple_character = 1 := by
  unfold lattice_coefficient_functional
  rw [Finset.sum_eq_single_of_mem grid_coefficient grid_coefficient_mem_box]
  · simp [integer_quadruple_character]
  · intro x _ hx
    simp [integer_quadruple_character, hx]

private lemma unit_lattice_weight_sum : lattice_weight_sum 4 1 integer_quadruple_character = 1 := by
  unfold lattice_weight_sum quartic_relation_sum
  have h0 : ∀ x, x ≠ grid_coefficient → ‖integer_quadruple_character x‖ = 0 := fun x hx => by simp [integer_quadruple_character, hx]
  rw [Finset.sum_eq_single_of_mem grid_coefficient grid_coefficient_mem_box (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem grid_coefficient grid_coefficient_mem_box (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem grid_coefficient grid_coefficient_mem_box (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem grid_coefficient grid_coefficient_mem_box (fun x _ hx => by simp [h0 x hx])]
  simp [integer_quadruple_character]

end product_circle_measure_bound

open product_circle_measure_bound in
theorem product_circle_measure_estimate : product_circle_measure_bound := by
  intro K hK ε hε
  have h := hK ε hε 1 integer_quadruple_character le_rfl
  rw [unit_lattice_weight_sum, unit_coefficient_norm] at h
  norm_num at h
  linarith

end w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
