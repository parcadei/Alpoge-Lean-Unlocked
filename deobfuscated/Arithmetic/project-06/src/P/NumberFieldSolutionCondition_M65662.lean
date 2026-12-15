import P.ParameterFamilyControl_M62577

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
open MvPolynomial NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open AbcStatement_1 (ht)
open Fintype (card)

theorem number_field_solution_condition : miller_rabin_witness_log_sq_bound := by
  intro hS F γ σ ι κ _ _ _ _ _ _ _ s r n M 𝒮 ρ c Y hι hY hW hme_100
  obtain ⟨E, _, _, _, y, exists_weighted_homogeneous_monic_relation, h_loc_19600, hy⟩ := hS γ ι κ F M M Y c hι hY hme_100
  obtain ⟨z, q, t₀, h_loc_18741, hw, hz, hq⟩ := hW E (algebraMap F E ∘ c) y hy
  classical
  refine ⟨E, inferInstance, inferInstance, inferInstance, Finset.univ.image y, z, q, t₀, h_loc_18741, hw, exists_weighted_homogeneous_monic_relation,
    Finset.card_image_le.trans (by simpa using hι), ?_, ?_, ?_⟩
  · simpa using h_loc_19600
  · intro b k
    obtain ⟨l, hl⟩ := hz b k
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, hl⟩
  · intro b I l k α
    simpa using hq b I l k α

end w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
