import P.PeriodFunctionSpace_M80517
import P.HomogeneousVanishingBound_M03651
import P.PadicComplexValuationPartialDeriv_M68534

set_option autoImplicit false
namespace PolynomialMethods
open finite_scale_index
def X.theta_growth_condition (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance) : Prop := ∀ D U₀ R, prime_finset_condition_6.hypersurface_root_condition R D U₀ → NumberFieldPolynomials_5.DyadicComplexityBounds S D U₀ (F R)
theorem J.core_of_explicit_bounds {F : J.Sc} {S : DerivationEmbeddingInvariance} (b : prime_finset_condition_6.arithmetic_valuation_hypothesis_1) (g : GradedFractionGenerators F) (n : ExplicitInequalities_1 F S) (a : X.number_field_valuation_property F S) (o : X.analytic_differentiability_condition_38 F S) : X.theta_growth_condition F S := fun D U₀ R h => by
  obtain ⟨r₀, l, _, r2, cont_diff_at_smul_fderiv_apply⟩ := b R D U₀ h
  obtain ⟨-, definable_of_prime_presentations, E, ⟨s, -, p, al, -⟩, r, -, q⟩ := h
  have k := n.nm D 3 R s (J.arithmetic_family_of_base s.1)
  exact ⟨⟨definable_of_prime_presentations, E, p, al, r, q⟩, J.hom_100 (J.linearized_chart_bound s (J.id_le_prime_power_window g R)), ⟨k.r, k.ζ⟩, a D R s ⟨E, p, al⟩, r₀, l.trans (J.id_le_prime_power_window g R), _, r2, cont_diff_at_smul_fderiv_apply,
    o D R r₀ s ⟨E, p, al⟩ r2 l⟩
end PolynomialMethods
