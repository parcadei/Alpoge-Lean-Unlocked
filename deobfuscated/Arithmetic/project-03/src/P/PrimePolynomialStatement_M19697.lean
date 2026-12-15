module

public import P.PolynomialFactorizationOfPrimeRing_M29338

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

private theorem exists_frobenius_derivation (hS : polynomial_filtration_hypothesis) (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] {𝒮 : SmoothHomogeneousPresentation k} {R : Type} [CommRing R] [Algebra k R] [CharP R p]
    (M : ProjectiveImageCriterion 𝒮 R) : ∃ δ : M.polynomial_ring_eq → R, FrobeniusDerivation p M.approximate_translations_of_small_range.base 1 δ := by
  have := M.smooth
  have h : M.approximate_translations_of_small_range.base.comp (algebraMap ℤ M.polynomial_ring_eq) = Int.castRingHom R := RingHom.ext_int _ _
  obtain ⟨δ, hδ, -⟩ := hS p ℤ M.polynomial_ring_eq R M.approximate_translations_of_small_range.base 1 _ (h ▸ int_fermat_quotient_frobenius_derivation)
  exact ⟨δ, hδ⟩

theorem prime_polynomial_statement_1 : polynomial_congruence_condition_1 := by
  intro hS hF hE p _ k _ _ 𝒮 R _ _ _ M
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.approximate_translations_of_small_range.injective p
  obtain ⟨δ, hδ⟩ := exists_frobenius_derivation hS p M
  have blo_104 f := hF p M.polynomial_ring_eq R 𝒮.Coord _ _ (M.univariate_coordinate_grading f) M.approximate_translations_of_small_range.base δ hδ
  choose h_arg_4253 h_arg_476 using fun f => hE p _ _ _ _ _ _ _ _ M.approximate_translations_of_small_range _ _ (blo_104 f).1
  choose ϖ hϖ using fun f i => hE p _ _ _ _ _ _ _ _ M.approximate_translations_of_small_range _ _ ((blo_104 f).2.1 i)
  exact ⟨fun l f => M.binary_polynomial_map_1.polynomial l.1 l.2 (h_arg_4253 f) (ϖ f), δ, h_arg_4253, ϖ, hδ,
    fun f => ⟨h_arg_476 f, hϖ f⟩, fun _ _ => rfl⟩

end w_arith.AbelianHeights_1.valuation_level_condition
