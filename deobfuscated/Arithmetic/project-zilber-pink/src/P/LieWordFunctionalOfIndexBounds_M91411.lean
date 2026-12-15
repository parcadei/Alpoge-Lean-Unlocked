import P.RatioEqOfHomogeneousEquivalence_M67243
import P.SiegelZilberPinkHeightBound_M91952
import P.HeightBoundReduction_M84747

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open IntermediateField

theorem lie_word_functional_of_index_bounds (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (S : DerivationEmbeddingInvariance) : analytic_number_field_condition_1 := analytic_condition_of_algebraic_theta_ratios fun D C x hx i j => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : DerivationEmbeddingInvariance, S.C D = C := ⟨⟨Function.update S.C D C⟩, Function.update_self D C S.C⟩
  have := adjoin.finiteDimensional ((S.C D).base 3 three_pos dvd_rfl).2.isIntegral
  refine isIntegral_trans (A := ℚ⟮(S.C D).ζ 3⟯) _ (IsAlgebraic.isIntegral ((SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1 ℚ⟮(S.C D).ζ 3⟯.toSubfield
    (Module.finBasis ℚ ℚ⟮(S.C D).ζ 3⟯).equivFun.injective.countable).2.1 _
    (((polynomial_continuity_condition_holds_1 D).1.image fun y => (S.C D).θ 3 y i / (S.C D).θ 3 y j).mono ?_)))
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := (S.C D).ex 3 σ three_pos dvd_rfl (f _ (mem_adjoin_simple_self ℚ _))
  obtain ⟨x', u, m, c⟩ := a x hx.1
  exact ⟨x', ((polynomial_continuity_condition_holds_1 D).2.1 x' (b _ _ _ m c).2.1).2 ((exists_alg_equiv_of_fixed_values S D σ x x' u m).1.trans (((polynomial_continuity_condition_holds_1 D).2.1 x hx.1).1 hx)),
    (ratio_eq_of_homogeneous_equivalence (b _ _ _ m c).2.2 i j).trans (map_div₀ σ _ _).symm⟩

end finite_scale_index.has_prescribed_valuation_exponents
