import P.IsIntegralOfPrimeLocalTests_M62199
import P.PolynomialExpressionBoundMapOfMonomial_M38263

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem block_normal_form_of_extension : DifferentialHypotheses → local_extension_hypothesis := by
  intro C n Z₀ B _ _ _ O Z Φ μ 𝓢 m t
  obtain ⟨a1, -, -, -, iterate_two_pow_le_ack, -⟩ := C.D1 n Z₀
  obtain ⟨evr_100, -, def_100, par_102, -⟩ := C.D1 n (Z t)
  refine ⟨fun z => iterate_two_pow_le_ack _ fun x hx => ?_, fun v z => ?_, fun a v w z => ?_⟩
  · obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := par_102 (c t) _ (evr_100 _ (L.integral_of_derivation_valuation_bounds t)).1 (evr_100 _ ((Z t).integral_of_derivation_valuation_bounds z)).1 (Φ t x) ⟨(CoordinateProportionality.minimal_prime_eq_ker_aeval L t h1 h2).1, (CoordinateProportionality.rational_bound_of_scaled_adjoint_pair _ _ _).1 hx⟩
    exact ⟨c₀, (a1 _ L.differential_at_center).1, h1, CoordinateProportionality.abs_val_form_le L t h1 h2 bracket_quadratic_form_le definable_formula_exists_arrays⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    exact ⟨c t, CoordinateProportionality.exists_finite_iterate_representatives L t h1 h2 v⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    have p := (c t).map_source (CoordinateProportionality.minimal_prime_eq_ker_aeval L t h1 h2).1
    exact CoordinateProportionality.polynomial_expression_bound_map_of_monomials L t h1 h2 ((evr_100 _ (L.integral_of_derivation_valuation_bounds t)).2 _ p).1 (def_100 _ (evr_100 _ (L.integral_of_derivation_valuation_bounds t)).1 _ p).1 a v w

end ProjectiveVarieties_1.centralizes_rational_vector
