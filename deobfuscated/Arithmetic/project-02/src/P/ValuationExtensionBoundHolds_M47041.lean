import P.FgAdjoinAndIsTranscendenceBasis_M69477

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem valuation_extension_bound_holds_2 : quantitative_condition_of_siegel_family := by
  intro k hF hN hA L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc hcs
  obtain ⟨h0, h1⟩ := hA L Ω F t ht ι s hs0 J κ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  have h := k.valuation_matrix_of_block_normal_form ht
  have hp : ∀ (x : Place_1 Ω F) (a : F), a ≠ 0 →
      weighted_extension_bound (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 (x.val (a / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le a)))) 0 :=
    fun x a ha => h.product _ (normalized_element_order_zero_and_val_ne_zero k.has_100 x ha).2.2
  have e := weighted_extension_bound.le h
    ((weighted_extension_bound.pol_100 h E.support fun x _ => ((hp x σ hσ.1).fg_adjoin_and_is_transcendence_basis h (affine_height_estimate hF ht hs0 x)).expansion_const_mul h (E x)).add h
      (weighted_extension_bound.group_condition_mul_right h ((exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels : ℝ) ⟨hcs, rfl⟩))
    ((weighted_extension_bound.pol_100 h (homogeneous_pullback_vanishing Ω s σ).support fun x _ => ((hp x φ hφ).fg_adjoin_and_is_transcendence_basis h (weighted_extension_bound.pol_100 h Finset.univ fun j _ =>
      (affine_height_estimate hF ht (hs' j).1 x).expansion_const_mul h (m j))).expansion_const_mul h (homogeneous_pullback_vanishing Ω s σ x)).add h
      ((polynomial_size_valuation_family k hN ht hs0 hσ.1 hσ.2.1).group_condition_mul_right h ((∑ j, m j * (exists_linear_derivation_matrix Ω (s' j)).finrank_adjoin_le_card_of_galois_labels : ℤ) : ℝ))) h1
  refine ⟨h0, le_of_eq_of_le (by simp [Finsupp.sum]) (e.trans_eq ?_)⟩
  simp only [exists_exponential_counting_parameters, Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
    zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

end w_arith.ValuedFieldExtensions_5.Inter
