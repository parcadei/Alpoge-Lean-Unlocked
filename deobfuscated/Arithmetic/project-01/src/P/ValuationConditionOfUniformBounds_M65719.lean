import P.WeightedIrreducibilityBounds_M55354
import P.ExistsUniversalSupportPolynomial_M87655
set_option autoImplicit false

namespace UniformPoints_1.ValuedFieldExtensions
open Set

theorem valuation_condition_of_uniform_bounds (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) : UniformPoints_1.valuation_tuple_of_minimality_and_basis := by
  intro k K _ _ _ _ fg σ _ _ _ _ _ ι _ ξ top J Δ O u i prime_condition_of_exponent_one tb mem v1 exists_local_derivation_coordinates hu
  obtain ⟨D, specialize_bivariate_coeffs_2, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg σ _ tb).1
  obtain ⟨⟨exists_monic_division_degree_bound, exists_invariant_of_bounded_degree⟩, -, -, valuation_of_transcendence_basis, -⟩ := dvd_of_frequently_pow_dvd k K fg σ O u i exists_local_derivation_coordinates
  obtain ⟨π, un, fac⟩ := exists_universal_support_polynomial O
  have d' := valuation_of_transcendence_basis π un
  obtain ⟨E, even_coordinate_form, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg σ _ d'.1).1
  have valuation_specialization_of_integral_generator : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine aev_100 k K fg σ O _ i (δ.restrictScalars ℤ) d' (by rwa [Function.update_self]) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · show δ _ ∈ O
      rw [δ.map_algebraMap]
      exact zero_mem O
    · show δ _ ∈ O
      rcases eq_or_ne j i with rfl | n
      · rwa [Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have decode_assignment : E i π = 1 := by simpa using even_coordinate_form.dual i i
  have inverse_matrix_relations : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using even_coordinate_form.dual i j
  have analytic_polynomial_data_condition_1 : ∀ a ∈ Algebra.adjoin k (range ξ), a ∈ O := fun a m => by
    induction m using Algebra.adjoin_induction with
    | mem x m => exact m.elim fun l e => e ▸ mem l
    | algebraMap c => exact exists_invariant_of_bounded_degree c
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  refine ⟨fun a => mem _, D, specialize_bivariate_coeffs_2, fun a x _ m => ?_⟩
  have st : ∀ y ∈ Algebra.adjoin k (range ξ), (Δ • D a) y ∈ Algebra.adjoin k (range ξ) := trace_span_of_paired_scalars (D a) prime_condition_of_exponent_one.1 (by
    rintro _ ⟨b, rfl⟩
    have := specialize_bivariate_coeffs_2.dual a b
    rcases eq_or_ne a b with rfl | n
    · rw [show D a (ξ (J a)) = 1 by simpa using this]
      exact one_mem _
    · rw [show D a (ξ (J b)) = 0 by simpa [n, n.symm] using this]
      exact zero_mem _) prime_condition_of_exponent_one.2
  have exists_injective_matrix_extension : ∀ j ≠ i, (Δ • D a) (u j) ∈ O := fun j n => analytic_polynomial_data_condition_1 _ (st _ (Algebra.subset_adjoin (hu j n)))
  have q := valuation_specialization_of_integral_generator _ (exists_quartic_duplication_matrix un.1 un.2.1 fac analytic_polynomial_data_condition_1 (IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))) (Δ • D a) st
    fun y my => ⟨E i y, valuation_specialization_of_integral_generator _ (decode_assignment ▸ one_mem O) (fun j n => inverse_matrix_relations j n ▸ zero_mem O) y my, valuation_specialization_of_integral_generator (Δ • D a - (Δ • D a) π • E i) (by
      show (Δ • D a) π - (Δ • D a) π * E i π ∈ O
      rw [decode_assignment, mul_one, sub_self]
      exact zero_mem O) (fun j n => by
      show (Δ • D a) (u j) - (Δ • D a) π * E i (u j) ∈ O
      rw [inverse_matrix_relations j n, mul_zero, sub_zero]
      exact exists_injective_matrix_extension j n) y my⟩) exists_injective_matrix_extension x m
  rwa [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, map_mul, v1, one_mul, O.valuation_le_one_iff] at q

end UniformPoints_1.ValuedFieldExtensions
