import P.AdjointGeneratingTriple_M27980

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone
open Ari_102.Pri_101 (BoundedLatticePairs)

def smooth_transition_chain_rule {A : DenseRationalPlaceSystem} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation

def prime_measure_bound_condition_1 : Prop := ∀ (A : DenseRationalPlaceSystem) (g : configuration_permutation_subgroup prime_measure_index) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  ArithmeticHypotheses.subobject_comparison_value A m φ (exists_bounded_metric_extension A g U) (exists_bounded_metric_extension A g U') = ArithmeticHypotheses.subobject_comparison_value A m φ U U'

def extend_with_witnesses : Prop := ∀ (A : DenseRationalPlaceSystem) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).exists_fixed_tripotent_of_idempotent x) + matrix_family_bilinear_form T.exists_maximal_ideal_of_valuation Θ.exists_maximal_ideal_of_valuation - isi_100 T.exists_maximal_ideal_of_valuation * √(2 * smooth_transition_chain_rule q Θ x) ≤
      (A.pl q).b T ((A.pl q).exists_fixed_tripotent_of_idempotent (x ⊞₂ Θ))

def weierstrass_series_ideal : Prop := ∀ (A : DenseRationalPlaceSystem) (_ : SubspaceDegree A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0),
    A.type_a_weight_parity_condition w → A.type_a_weight_parity_condition Θ →
  weighted_atlas_transform.is_bounded_integral_filtration w R → weighted_atlas_transform.is_bounded_integral_filtration Θ R → 0 < N →
  smooth_transition_chain_rule q (m • Θ) (m • w) ≤ m * (A.homogeneous_gradient_estimate q ((N : ℝ≥0) • w) Θ + m * isi_100 Θ.exists_maximal_ideal_of_valuation ^ 2 / (2 * N))

def prime_measure_condition_5 : Prop := card_common_zeros_le_of_not_dvd → curve_point_bound_3
def prime_measure_bound_1 : Prop := exists_dvd_of_box_dimension → curve_point_bound_3 → degree_bound_of_mem_box_1

structure LatticeSpanningWitness : Prop where
  valuation_extension_of_approximation : degree_bound_of_mem_box_1
  t1 : adjoint_mem_and_neg_eigenvalue
  t2 : adjoint_translation_formula
  matrix_submodule_bound_combined : AdjointGeneratingTriple
  integral_base_of_positive_level : multivariate_polynomial_condition_29
  valuation_of_lie_reduction_1 : finite_prime_condition
  polynomial_criterion_of_valuation_reduction : prime_local_pairing_lower_bounds
  t8 : prime_measure_bound_condition_1
  g1 : extend_with_witnesses
  g2 : weierstrass_series_ideal

theorem prime_measure_bound_of_common_zeros (c1 : exists_dvd_of_box_dimension) (c2 : card_common_zeros_le_of_not_dvd) (curve_point_bound_of_auxiliary_bounds : prime_measure_condition_5) (valuation_extension_of_approximation : prime_measure_bound_1) (t1 : adjoint_mem_and_neg_eigenvalue) (t2 : adjoint_translation_formula) (matrix_submodule_bound_combined : AdjointGeneratingTriple) (integral_base_of_positive_level : multivariate_polynomial_condition_29)
    (valuation_of_lie_reduction_1 : finite_prime_condition) (polynomial_criterion_of_valuation_reduction : prime_local_pairing_lower_bounds)
    (t8 : prime_measure_bound_condition_1) (g1 : extend_with_witnesses) (g2 : weierstrass_series_ideal) : LatticeSpanningWitness :=
  ⟨valuation_extension_of_approximation c1 (curve_point_bound_of_auxiliary_bounds c2), t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, t8, g1, g2⟩

end w_arith.E.BlockNormalForm
