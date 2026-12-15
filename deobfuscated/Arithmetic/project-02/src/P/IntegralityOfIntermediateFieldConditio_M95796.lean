module
public import P.DerivationEvaluationChainRule_M86687

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
open w_arith.V.CoprimeSumHypotheses
open Fintype (card)

theorem integrality_of_intermediate_field_conditions (h_le_7000 : derivation_evaluation_chain_rule_1) (hroots : vanishing_transfers_to_specializations) (hlo_136 : intermediate_field_polynomial_condition_82)
    (htan : intermediate_field_relation_condition_4) (hint : intermediate_field_polynomial_condition_75) : integral_extension_condition_4 := by
  intro place projection_mul_transport_absorb ext a G G' exists_square_parameter_configuration exists_weighted_homogeneous_monic_relation γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ e c t ϑ hcard hsize hvalid hreg hind
  obtain ⟨κ, hc, D, hfg, commuting_matrix_polynomial_relation⟩ := hlo_136 projection_mul_transport_absorb h_le_7000 γ σ Ω s r 𝒮 c t ϑ hreg hind
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  choose q hq using fun b => hint place projection_mul_transport_absorb ext h_le_7000 hroots a G G' exists_square_parameter_configuration exists_weighted_homogeneous_monic_relation γ σ Ω s r g 𝒮 ρ c κ hc (D b) hfg
    hs hcard hsize
  refine ⟨fun b k => (D b ⟨c k, hc k⟩ : Ω), q, t, ϑ, fun b I l k => (hq b).1 I l k, hreg, commuting_matrix_polynomial_relation, ?_⟩
  intro S' _ _ t' h_loc_19482 _ h_loc_13664 b
  exact ⟨htan projection_mul_transport_absorb ext h_le_7000 hroots γ σ Ω s r 𝒮 ρ e c κ hc (D b) hfg hvalid S' t' h_loc_19482 h_loc_13664,
    fun I y hI wed_100 l => (hq b).2 S' t' h_loc_19482 h_loc_13664 I y hI wed_100 l⟩

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
