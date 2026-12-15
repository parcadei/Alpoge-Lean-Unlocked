import P.DifferentialWeierstrassCoordinates_M32608
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.IsTranscendenceBasisSumElim_M92380
import P.PolynomialExpressionBoundMapOfMonomial_M83412
import P.WeierstrassInvariantsAndTorsionMem_M75435

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuationFiltration_1
open Filter Submodule Set block_submodule
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility disjoint_average_norm_dist_bounds)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open DynamicalSetting_1 (base_field)

theorem bounded_product_ring_of_extension {K : Type} [Field K] [Algebra base_field K] (h : extension_valuation_condition base_field K) : BoundedProductRing base_field K :=
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field K
  ⟨h, derivation_frame_base_change⟩

theorem uniform_intermediate_valuation_condition : UniformBounds_1.valuation_extension_hypothesis_8 := by
  intro pow frobenius_semilinear_generation Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb exists_valuation_comparison_family exists_iterate_stable_prime_subset gt
  obtain ⟨W, hW⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  obtain ⟨m, m1, c, l, b, E, V, F, definable_iterate_growth_bounds, inverse_matrix_relations, restricted_exponent_type, -, g_of_lefschetz_and_symmetric_operators, hF, h⟩ := frobenius_semilinear_generation Ω R τ κ t y D h_loc_11233 tb exists_valuation_comparison_family exists_iterate_stable_prime_subset gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := is_transcendence_basis_sum_elim definable_iterate_growth_bounds
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => g_of_lefschetz_and_symmetric_operators _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, weighted_polynomial_value, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := bounded_product_ring_of_extension h_loc_11233
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R exists_valuation_comparison_family.fg exists_iterate_stable_prime_subset L (Fin n) ι hι
  have r2 : BoundedProductRing base_field R := bounded_product_ring_of_extension (h_loc_11233.trans exists_valuation_comparison_family.fg)
  have add_le_mul_add_div : BoundedProductRing base_field L := bounded_product_ring_of_extension (h_loc_11233.trans fL)
  obtain ⟨e, odd_box_size_mul_square, e0⟩ := (Submodule.ne_bot_iff E).1 inverse_matrix_relations
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨shifted_commutator_sandwich_eq_zero, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations W hW Ω L
    have fr : ∃ᶠ p in InseparableResidueComparison, p % m = 1 := finite_place_sum_bound m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, mul_vec_mem⟩ := (fr.and_eventually (shifted_commutator_sandwich_eq_zero.and ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (finite_singleton (∏ i, ι i e))).and
      ((scaled_product_le_scaled_sq _ _ (fg_span (finite_singleton (∏ i, ι i e))) (fg_of_adjoin_range_eq_top weighted_polynomial_value)).1.and ((hW.mem R e).and ev))))).exists
    refine transpose_mul_form_eq_form_mul.2.2 ?_ (mem_span_singleton_self _)
    rw [projection_eq_of_bracket_eq_zero.1, image_singleton, span_singleton_le_iff_mem]
    have := mul_vec_mem p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 odd_box_size_mul_square closed_pair_orbit_bound, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, polynomial_size_bound_5, rfl⟩
    exact ⟨g, subset_span polynomial_size_bound_5, rfl⟩
  obtain ⟨a, scaled_different_family, a0⟩ := addition_formula_derivatives ψ ι (ind _ ψ li) (restricted_exponent_type odd_box_size_mul_square) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ scaled_different_family).1, a0⟩

end UniformBounds_1.ValuationFiltration_1
