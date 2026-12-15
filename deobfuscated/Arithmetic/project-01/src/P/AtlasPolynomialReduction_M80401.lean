import P.BihomogeneousAtlasHypotheses_M32477
import P.ExistsValuationComparisonFamily_M89082
import P.LocalCongruenceOfIntertwining_M77072
set_option autoImplicit false

namespace ProjectiveVarieties_1.D
attribute [local irreducible] relation_monomials sum_relation_monomials matrix_action_on_polynomial in
theorem atlas_polynomial_reduction : BihomogeneousAtlasHypotheses → eq_zero_of_vanishes_on_rational_blocks → polynomial_encoding_of_scaled_matrix_action := by
  intro o exists_continuous_polynomial_divided_difference s N c d
  obtain ⟨t, ψ, k⟩ := siegel_locus_condition.elim o.matrix_action_on_polynomial o.valuation_integrality_4 s N c d
  obtain ⟨a, e, h⟩ := extend_with_witnesses.exists_rational_matrix_polynomials o.matrix_action_on_polynomial o.exists_ratio_generators o.smooth o.move o.field_valuation_condition_22 s N c d
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => (h K y).1⟩, exists_continuous_polynomial_divided_difference N 1, fun K _ _ O y w g γ m => ?_⟩, fun K _ _ y => ⟨fun O => (k K O y).symm, fun γ => ((h K y).2 γ).1⟩⟩
  obtain ⟨u, hu⟩ := extend_with_witnesses.exists_gl_of_dyadic_inverse O w m.1
  obtain ⟨v, wed_100⟩ := extend_with_witnesses.exists_gl_of_dyadic_inverse O w m.2
  exact (k K O _).1 (((h K y).2 _).2 O u v hu wed_100 ((k K O y).2 g))
end ProjectiveVarieties_1.D
