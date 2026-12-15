import P.ExistsCurveDerivationBound_M02962

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.D

attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem polynomial_bound_of_homogeneous_atlas : BihomogeneousAtlasHypotheses → local_expansion_over_valuation_subrings → polynomial_value_compatibility_transfer → ∀ a b, 0 < a → 0 < b → valuation_index_relation a b := by
  intro o fib sum_vanishes_iff_on_uniqueness_sets a b ha hb s N n d t E _ _ x ψ top exists_iterate_stable_prime_subset g_of_lefschetz_and_symmetric_operators
  obtain ⟨𝒯, fin, hT⟩ := period_coordinate_list.exists_curve_derivation_bound x ψ
  obtain ⟨p, m, τ, π, g, definable_formula_forall_of_reindex, h_loc_21154, ga, fr⟩ := fib s N n d a b E (sum_relation_monomials x) 𝒯 ha hb exists_iterate_stable_prime_subset fin
    fun T q O exists_invariant_of_bounded_degree l => ⟨_, 1, g_of_lefschetz_and_symmetric_operators O ((hT O exists_invariant_of_bounded_degree).1 ⟨T, q, l⟩), (o.matrix_action_on_polynomial _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, sum_vanishes_iff_on_uniqueness_sets E _ t p m x ψ τ π top definable_formula_forall_of_reindex h_loc_21154 fun O exists_invariant_of_bounded_degree => by simpa only [hT O exists_invariant_of_bounded_degree, Num_100] using fr O exists_invariant_of_bounded_degree,
    fun α => period_coordinate_list.reindex_modular_coordinates _ _ _ _ (ga α)⟩

end ProjectiveVarieties_1.D
