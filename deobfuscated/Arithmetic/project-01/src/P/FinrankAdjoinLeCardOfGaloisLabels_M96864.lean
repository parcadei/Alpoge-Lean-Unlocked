import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.OfLocalJacobianCriterion_M66766
set_option autoImplicit false

namespace CanonicalHeights_1.P.pointed_space_comparison
open NumberField w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.Neron_1

theorem finrank_adjoin_le_card_of_galois_labels {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} {m : AffineFunctionFieldModel L K g} {𝔞 : Set L'} {H H' : ℝ}
    (h : H ≤ H') : model_height_condition m 𝔞 H → model_height_condition m 𝔞 H' := fun ⟨I, a, b, c⟩ => ⟨I, a, b, c.trans h⟩

theorem even_theta_relation_estimate {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {m : AffineFunctionFieldModel L K g} {H H' : ℝ}
    (h : H ≤ H') : affine_model_height_bound m H → affine_model_height_bound m H' := fun ⟨L₁, i, j, a, k⟩ => ⟨L₁, i, j, a, fun L' K' _ _ _ _ _ b hb => finrank_adjoin_le_card_of_galois_labels h (k L' K' b hb)⟩

theorem dedekind_condition_of_adic_pushout (lb : equivariant_family_dedekind_field_condition) (is_semisimple_ad_of_commuting : intermediate_field_valuation_condition_39.lang_silverman_bound_1) (eval_eq_zero_of_aeval_eq_zero_of_indep : exists_compatible_ring_hom_over_embedding) : filtered_model_lift_of_affine_height_bounds := by
  intro K _ A H H'
  have main : ∀ {H H' : ℝ} (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))), 1 ≤ H → (∀ w ∉ S, A.local_reduction_condition_2 w) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
      (∀ ω : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, ω.Regular_1 → affine_model_height_bound ω H') → rooted_direction_relation A H := fun S h1 h2 h3 h4 h5 =>
    ⟨h1, ⟨S, h2, h3⟩, fun ω hω => ⟨even_theta_relation_estimate h4 (h5 ω hω), lb _ _ _ ω _ (fun x hx => by
      obtain ⟨L, _, _, _, y, hy⟩ := exists_number_field_root_minpoly hx
      obtain ⟨A', ψ, c⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep K L (algebraMap K L) A
      exact ofl_100 ψ hx hy c.1 c.2.1) hω (even_theta_relation_estimate h4 (h5 ω hω)), fun 𝒩 h => (is_semisimple_ad_of_commuting K A ω 𝒩 hω h _).2 (even_theta_relation_estimate h4 (h5 ω hω))⟩⟩
  exact ⟨fun h ⟨h1, ⟨S, h2, h3⟩, h5⟩ => main S (h1.trans h) h2 (h3.trans h) h fun ω hω => (h5 ω hω).1, main⟩

end CanonicalHeights_1.P.pointed_space_comparison
