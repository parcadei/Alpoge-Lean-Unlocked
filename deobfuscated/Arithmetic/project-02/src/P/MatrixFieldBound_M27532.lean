import P.TendstoOfFlatValuationTransfer_M36406

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem matrix_field_bound : intermediate_valuation_restriction_1 := by
  intro k hF hP hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Z int_109
  have hC := k.has_100
  have := ht.infinite_of_trivial_reduction
  obtain ⟨Φ, hs⟩ := exists_related_labelled_polynomials hs0
  obtain ⟨-, -, -, lie_bracket_matrix_intertwine, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨Z₁, a1, a2⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l₁, h₁⟩ := hP L ι (Z ∪ Z₁) (by simp [int_109, a1])
  obtain ⟨⟨n₁, -⟩, -⟩ := a2 l₁ fun z hz => h₁ z (Finset.mem_union_right _ hz)
  obtain ⟨Z₂, evr_100, blm_100⟩ := hG L Ω F t ht ι s hs0 Φ (homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s l₁)).support hs
  obtain ⟨l₂, h₂⟩ := hP L ι Z₂ evr_100
  obtain ⟨⟨n₂, m₂, -⟩, hd⟩ := blm_100 l₂ h₂
  have p₂ := (lie_bracket_matrix_intertwine _ n₂).2.1 m₂
  by_cases h0 : homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s l₁) = 0
  · exact ⟨l₁, fun z hz => h₁ z (Finset.mem_union_left _ hz), n₁, fun y => by simp [h0]⟩
  have hu0 := div_ne_zero n₁ n₂
  have hu : ∀ y : Place_1 Ω F, y.valuation_pow_degree_le_of_total_degree_le (filtered_span_power_bound Ω s l₁ / filtered_span_power_bound Ω s l₂) =
      homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s l₁) y - homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s l₂) y := fun y => by
    simp [homogeneous_pullback_vanishing, y.ord_div hC.intermediate_field_polynomial_condition_holds_6 n₁ n₂, holomorphic_order_eq_valuation_exponent hC.algebraic_relation n₁, holomorphic_order_eq_valuation_exponent hC.algebraic_relation n₂]
  have hc0 : ∀ (y : Place_1 Ω F) (c : Ω), y.valuation_pow_degree_le_of_total_degree_le (algebraMap Ω F c) = 0 := fun y c => by
    rcases eq_or_ne c 0 with rfl | h
    · rw [map_zero, y.valuation_eq_exp_neg_order]
    · exact hC.field_algebra_condition Ω F y c h
  have hnc : ∀ c, filtered_span_power_bound Ω s l₁ / filtered_span_power_bound Ω s l₂ ≠ algebraMap Ω F c := fun c h => h0 (Finsupp.ext fun y => by
    by_contra hy
    have := hu y
    rw [h, hc0, hd y (Finsupp.mem_support_iff.2 hy), sub_zero] at this
    exact hy this.symm)
  obtain ⟨D, hD⟩ := hC.continuous_polynomial_eq Ω F _ hnc
  let X : Frame Ω F := ⟨_, D, hD⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((Z.image fun z => l₁ ⬝ᵥ z / l₂ ⬝ᵥ z) ∪
    (X.K.support.image fun y => y.val X.x).preimage (algebraMap L Ω) (algebraMap L Ω).injective.injOn)
  have e : filtered_span_power_bound Ω s (l₁ - c • l₂) = (X.x - algebraic_relation_of_cofinite_specializations Ω c) * filtered_span_power_bound Ω s l₂ := by
    rw [sub_mul, div_mul_cancel₀ _ n₂]
    simp [filtered_span_power_bound, algebraic_relation_of_cofinite_specializations, sub_mul, Finset.mul_sum, mul_assoc]
  have hx := sub_ne_zero.2 (hnc (algebraMap L Ω c))
  refine ⟨l₁ - c • l₂, fun z hz h => hc (Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, hz, ?_⟩)),
    e ▸ mul_ne_zero hx n₂, fun y => ?_⟩
  · rw [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at h
    have := h₁ z (Finset.mem_union_left _ hz)
    rw [h] at this ⊢
    exact mul_div_cancel_right₀ _ (right_ne_zero_of_mul this)
  have e1 : homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s (l₁ - c • l₂)) y = y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraic_relation_of_cofinite_specializations Ω c) + homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s l₂) y := by
    rw [e, homogeneous_pullback_vanishing, homogeneous_pullback_vanishing, Finsupp.add_apply, Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation (mul_ne_zero hx n₂),
      holomorphic_order_eq_valuation_exponent hC.algebraic_relation n₂, hC.intermediate_field_polynomial_condition_holds_6 Ω F y _ _ hx n₂, add_assoc]
  rw [e1]
  rcases (show (0 : ℤ) ≤ _ from p₂ y).eq_or_lt with h | h
  · by_contra h1
    have h2 := (k.place_algebra_condition Ω F X y).2.2 1 (-algebraMap L Ω c) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at h2
    refine hc (Finset.mem_union_right _ (Finset.mem_preimage.2 (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 ?_,
      y.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (Or.inr ?_)⟩)))
    · unfold algebraic_relation_of_cofinite_specializations at h1
      omega
    · unfold algebraic_relation_of_cofinite_specializations at h1
      omega
  · have h1 : homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s l₁) y = 0 := by_contra fun h' => h.ne' (hd y (Finsupp.mem_support_iff.2 h'))
    have h2 := hu y
    rw [sub_eq_add_neg, algebraic_relation_of_cofinite_specializations, ← map_neg, y.order_add_of_order_lt_1 hC hu0 (by rw [hc0]; omega)]
    omega

end w_arith.ValuedFieldExtensions_5.Inter
