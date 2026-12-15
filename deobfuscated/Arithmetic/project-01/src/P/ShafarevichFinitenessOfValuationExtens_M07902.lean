import P.ValuationReductionLaws_M50898
import P.ExistsNormalizedGenericPoint_M76942
import P.Valuation_InterField_M18345

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces_1

theorem shafarevich_finiteness_of_valuation_extension : substitution_and_coefficient_derivation_laws → valuation_bound_condition_3 → shafarevich_finiteness_1 := fun exists_subst_hom_preserving_constant st n d d3 Ω _ _ _ T => by
  classical
  obtain ⟨F, _, _, _, T', j, fg, period_pairing_sequence, hj⟩ := assemble_complex_blocks.field T
  obtain ⟨S, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := NoetherianPrimeIdeals.exists_ring_model_of_galois_rat_func (Φ := fun P u => ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : bounded_family_indices n d → F,
    (∀ O : ValuationSubring F, (∀ c ∈ T', c ∈ O) → iterated_derivative_bound O (weighted_eval_linear y)) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 →
      ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (weighted_eval_linear y)) ∈ s) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 F Ω T' fg⟩
  choose! s hs using s2
  refine ⟨s1.toFinset.biUnion s, fun G hG cont_diff_at_smul_fderiv_apply => ?_⟩
  obtain ⟨y, e⟩ : ∃ y : bounded_family_indices n d → F, weighted_eval_linear y = map j G := ⟨_, NoetherianPrimeIdeals.gram_form_eq_quadratic_of_sum (hG.map j)⟩
  obtain ⟨q, minpoly_eq_of_monic_irreducible, a, a'⟩ := mul_vec_eq_zero_of_det_ne_zero F y
  obtain ⟨γ, h⟩ := hs q minpoly_eq_of_monic_irreducible y (fun O hO => (hj O hO).elim fun i embed_doubled_index =>
    ⟨map i G, by rw [map_map, embed_doubled_index, e], ((exists_subst_hom_preserving_constant n _ G).2.2.2.2.2.1 _ i).2.2.2.2 cont_diff_at_smul_fderiv_apply⟩) a a'
  rw [e, map_map, period_pairing_sequence] at h
  exact ⟨γ, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 minpoly_eq_of_monic_irreducible, h⟩⟩

end SmoothHypersurfaces_1
