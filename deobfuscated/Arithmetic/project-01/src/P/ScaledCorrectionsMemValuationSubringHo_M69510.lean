import Mathlib
import P.BinaryPolynomial_M57542
import P.BinaryPolynomial_M57132
import P.OnePointFactorNeZero_M59552

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open NumberField

theorem P.scaled_corrections_mem_valuation_subring_holds : RationalBoxApproximation.scaled_corrections_mem_valuation_subring := fun _ _ _ w _ hp hwp =>
  ⟨fun _ h1 hn => P.finite_place_nat_eq_one_of_lt_prime w hp hwp h1 hn,
    fun _ _ exists_weighted_homogeneous_monic_relation hwu => P.place_power_le_of_minpoly_degree w hp hwp exists_weighted_homogeneous_monic_relation hwu⟩

theorem P.binary_polynomial_of_tensor_lattice : RationalBoxApproximation.BinaryPolynomial_1 := fun _ _ _ w _ hp hwp _ _ a b hcard => by
  obtain ⟨c, -, -, hc⟩ := BinaryPolynomial_1 w hp hwp Finset.univ (by simpa using hcard) a b
  exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩

theorem P.finite_place_chordal_distance_laws : RationalBoxApproximation.finite_place_chordal_distance_properties := fun _ _ _ w a b c =>
  ⟨by rw [P.chordal_distance_affine, max_comm 1 (w a), max_comm 1 (w b)], P.local_oscillation_le_one w _ _, P.local_oscillation_symmetric w _ _,
    P.local_oscillation_ultrametric w _ _ _ (P.one_point_factor_ne_zero b), fun ha => P.affine_distance_lt_one_iff w ha⟩

theorem P.rational_box_approximation_1 : RationalBoxApproximation.finite_place_discrepancy_triangle_inequality := fun _ _ _ _ _ _ _ _ D Λ a b c => by
  convert finite_place_discrepancy_triangle_inequality D Λ a b c using 0

theorem P.rational_box_approximation_holds : RationalBoxApproximation.exists_reverse_compatibility_same_weight := fun _ _ _ _ _ _ _ _ Λ => exists_reverse_compatibility_same_weight Λ

theorem P.rational_box_approximation_2 : RationalBoxApproximation.local_evaluation_statistic_eq_zero := fun _ _ _ _ _ _ S τ x => local_evaluation_statistic_eq_zero S τ x

end NumberFieldPolynomials_1
