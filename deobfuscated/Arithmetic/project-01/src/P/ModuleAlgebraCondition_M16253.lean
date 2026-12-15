module
public import P.FieldEmbeddingOfRelativeAlgebraicClosu_M99488
public import P.ExistsGradedDerivationLift_M49041

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.place_bound_under_extension
open Module

theorem module_algebra_condition : dedekind_integral_extension_condition := by
  intro L K L₃ K₃ L' K' _ _ _ _ _ _ _ _ _ _ p q j c φ β hK hpq nonvanishing_on_closed_ball_of_frequently hφ hβ hfin
  subst hβ
  obtain ⟨f, hfq, hf⟩ := equivariant_family_dedekind_ideal_bound.exists_graded_derivation_lift β c φ
    (field_embedding_of_relative_algebraic_closure p q hK hpq nonvanishing_on_closed_ball_of_frequently) hφ hfin
  exact ⟨f, hfq, hf.1, hf⟩

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.place_bound_under_extension
