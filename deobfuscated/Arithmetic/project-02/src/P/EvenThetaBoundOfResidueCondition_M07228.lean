import P.IsNonzeroModPrime_M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

theorem even_theta_bound_of_residue_condition (h_arg_5840 : is_nonzero_mod_prime) (special_linear_element_1 : is_unit_mod_prime)
    (product : is_square_mod_prime) (levels : modular_prime_condition_2) (base : prime_residue_bound_2) :
    even_theta_bound_1 fun S U lam _ => theta_measure_condition_1 S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.meromorphic_data; omega
  obtain ⟨eventually_norm_sub_fderiv_le_second_variable, norm_kronecker_eq_mul⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := h_arg_5840 p W (o + 1) _ ξ _ (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) (fun y => (X.energy_gap_le_perturbed_norm_sq y).map hφ)
    hξ.2 hξ.1.1 eventually_norm_sub_fderiv_le_second_variable norm_kronecker_eq_mul
  have PeriodIsogenyData := special_linear_element_1 p W (o + 1) _ ξ _ _ odd hξ.1.1 eventually_norm_sub_fderiv_le_second_variable T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 eventually_norm_sub_fderiv_le_second_variable PeriodIsogenyData z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem prime_residue_of_height_one_bound (h_arg_5840 : is_nonzero_mod_prime) (special_linear_element_1 : is_unit_mod_prime)
    (product : is_square_mod_prime) (levels : modular_prime_condition_2) (base : prime_residue_bound_2) (polynomial_bound_of_height_one : modular_prime_hypothesis) :
    prime_residue_condition_8 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact polynomial_bound_of_height_one p W Dg S U lam m hU hI ok full agree
    (even_theta_bound_of_residue_condition h_arg_5840 special_linear_element_1 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end w_arith.AllDegreesForm_1.ExactFibreBounds
