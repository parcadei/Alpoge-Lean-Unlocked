import P.BihomogeneousAtlasHypotheses_M32477
import P.ExistsValuationComparisonFamily_M89082
set_option autoImplicit false

namespace ProjectiveVarieties_1.D
theorem polynomial_condition_of_dedekind : DedekindValuationHypotheses → eq_zero_of_vanishes_on_rational_blocks → universal_polynomial_family_action := by
  intro o exists_continuous_polynomial_divided_difference N c d q
  obtain ⟨t, ψ, a, e, h⟩ := extend_with_witnesses.exists_universal_polynomial_system o.subst o.smooth o.move o.ring_compatibility_1 N c d q (universal_polynomial_component N d q) fun _ => rfl
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => ((h K).2 y).1⟩, exists_continuous_polynomial_divided_difference N q, fun K _ _ O y w g γ m => ?_⟩, fun j => extend_with_witnesses.hom _, fun K _ _ => ⟨(h K).1, fun y => ⟨((h K).2 y).2.1, fun γ => (((h K).2 y).2.2 γ).1⟩⟩⟩
  obtain ⟨u, hu⟩ := extend_with_witnesses.exists_gl_of_dyadic_inverse O w m.1
  obtain ⟨v, wed_100⟩ := extend_with_witnesses.exists_gl_of_dyadic_inverse O w m.2
  exact (((h K).2 _).2.1 O).2 ((((h K).2 y).2.2 _).2 O u v hu wed_100 ((((h K).2 y).2.1 O).1 g))
end ProjectiveVarieties_1.D
