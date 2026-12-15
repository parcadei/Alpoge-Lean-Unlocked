import P.ValuationRingSolutionReduction_M97090
import P.ExistsEvalEncoding_M13495

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6.polynomial_identity_property_1
open MvPolynomial IntermediateField rational_matrix_subspace_power_bounds
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

theorem integral_chain_matrix_specialization {O' : ValuationSubring Ω} {E' : IntermediateField k Ω} (hle : E ≤ E') (hO : Over k O)
    (G : Finset (MvPolynomial ι Ω)) (hG : exists_finite_coefficients_of_mem_adjoin G ⊆ E) {x : ι → Ω} (h0 : ∀ g ∈ G, eval x g = 0)
    (hd : polynomial_generation_over_subrings G {P | ChainMatrixConditions P E ∧ eval x P = 0})
    (hc : ∀ a ∈ Algebra.adjoin k (exists_finite_coefficients_of_mem_adjoin G), a ∈ O ∧ a ∈ O' ∧ (O.valuation a < 1 ↔ O'.valuation a < 1))
    {h : MvPolynomial ι k} (H : AffineLieMorphism E' O' x m h) : AffineLieMorphism E O x m h := by
  obtain ⟨V, ⟨h1, h2, w, h3⟩, h4⟩ := H
  have hR : ∀ r ∈ Algebra.adjoin k (exists_finite_coefficients_of_mem_adjoin G), r ∈ E' := fun r hr => hle ((Algebra.adjoin_le hG : _ ≤ E.toSubalgebra) hr)
  refine chain_matrix_coefficient_valuation hO x w h fun j Q P a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack => ?_
  let A : Subring Ω := E.toSubring ⊓ O.toSubring
  let c : k →+* A := (algebraMap k Ω).codRestrict A fun a => ⟨E.algebraMap_mem a, hO a⟩
  have hA : ChainMatrixConditions (MvPolynomial.map (algebraMap k Ω) h ^ j * bind₁ (fun i => MvPolynomial.map (algebraMap k Ω) (w i)) Q - P)
      A := fun α => by
    obtain ⟨Q, rfl⟩ := exists_hom_of_period_map A.subtype Q fun α => ⟨⟨_, a1 α, a2 α⟩, rfl⟩
    have e : ∀ T : MvPolynomial ι k, MvPolynomial.map (algebraMap k Ω) T =
      MvPolynomial.map A.subtype (MvPolynomial.map c T) := fun T => (MvPolynomial.map_map c A.subtype T).symm
    simp only [e]
    rw [← map_bind₁, ← map_pow, ← map_mul, coeff_sub, coeff_map]
    exact sub_mem (Subtype.property _) ⟨a3 α, (O.valuation_le_one_iff _).1 (le_one_sub_inv_mul α).le⟩
  obtain ⟨a, evr_100, blm_100⟩ := hd A (fun r hr => ⟨hG hr, (hc r (Algebra.subset_adjoin hr)).1⟩) _ ⟨fun α => (hA α).1, by
    rw [map_sub, map_mul, map_pow, eval_map_algebra_map_eq_aeval, ← iterate_two_pow_le_ack, sub_eq_zero, ← funext fun a => eval_map_algebra_map_eq_aeval x (w a)]
    exact congrArg _ (eval₂Hom_bind₁ _ _ _ _)⟩ hA
  exact valuation_ring_solution_reduction G (fun r hr => hle (hG hr)) (fun r hr => ⟨(hc r hr).1, (h1 r (hR r hr)).2 (hc r hr).2.1,
    (hc r hr).2.2.trans (valuation_aeval_lt_one_iff_mem_span h1 (hR r hr)).symm⟩) h2 h0 h3 h4 j Q P a a2 le_one_sub_inv_mul (fun g α => (evr_100 g α).2) blm_100

end
end ValuedFieldExtensions_6.polynomial_identity_property_1
