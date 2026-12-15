import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220
import P.OrderSubConstIff_M18351

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem integral_pair_condition_holds_1 : integral_pair_condition := by
  intro hC hK h_le_3895 hF hS int_109 h_loc_24376 L Ω F _ _ _ _ _ _ b S V hb hV f β hf hβ a ha h1
  have ch := h_le_3895 L Ω F b S V hb hV f hf
  have := hb.infinite_of_trivial_reduction
  have tendsto_inv_pow_at_top_zero := fun i => (hV.valuation_eq_one_iff_red_ne_zero (h1 i).le).1 (h1 i)
  have a0 : a ≠ 0 := fun h => by simpa [h] using h1 β.1
  have fin : {γ : S.monodromy_comparison_condition | V.EquivariantDomainMap f γ ∧ V.ev γ a = 0}.Finite := by
    refine (Set.finite_iUnion fun i => (hC.algebraic_relation L (S.K i) _ (tendsto_inv_pow_at_top_zero i)).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h2, h3⟩
    exact Set.mem_iUnion.2 ⟨i, P, fun h => (P.value_ne_zero_iff_order_eq_zero hC (tendsto_inv_pow_at_top_zero i) (ch.reg a ha _ h2)).2 h h3, rfl⟩
  obtain ⟨g, hg, sep⟩ := hS L Ω F b S V hb hV f (insert β fin.toFinset) hf fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    exacts [hβ, (fin.mem_toFinset.1 hγ).1]
  obtain ⟨n, hn⟩ := h_loc_24376 L Ω F b S V hb hV f hf g hg
  obtain ⟨ν, hν⟩ := Infinite.exists_notMem_finset
    (fin.toFinset.image fun γ => (V.ev γ (f ^ n) - V.ev β (f ^ n)) / (V.ev β g - V.ev γ g))
  obtain ⟨hf', p1, p2⟩ := hn ν
  obtain ⟨R, hR⟩ := ch.ring
  have cm := ch.const _ (hb.pol_103 ν)
  have m1 : f ^ n ∈ V.A Ω f := hR.le (R.pow_mem (hR.ge ch.self) n)
  have dot_product_singleton_words : algebraic_relation_of_cofinite_specializations Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge cm) (hR.ge hg))
  have admissible_polynomial_family_estimate : ∀ γ, V.EquivariantDomainMap f γ → V.ev γ a = 0 → V.ev γ (f ^ n + algebraic_relation_of_cofinite_specializations Ω ν * g) = V.ev β (f ^ n + algebraic_relation_of_cofinite_specializations Ω ν * g) →
      V.ReciprocalAffineCharts Ω f β γ := fun γ h2 h3 h4 => by
    have hγ := fin.mem_toFinset.2 ⟨h2, h3⟩
    refine sep β (Finset.mem_insert_self _ _) γ (Finset.mem_insert_of_mem hγ) (by_contra fun h5 => hν ?_)
    rw [ch.ev_add _ h2 _ m1 _ dot_product_singleton_words, ch.ev_add _ hβ _ m1 _ dot_product_singleton_words, ch.ev_mul_congr _ h2 _ cm _ hg, ch.ev_mul_congr _ hβ _ cm _ hg,
      ch.eventually_eq_of_finite γ _ ν (by simp), ch.eventually_eq_of_finite β _ ν (by simp)] at h4
    exact Finset.mem_image.2 ⟨γ, hγ, by rw [div_eq_iff (sub_ne_zero.2 h5)]; linear_combination h4⟩
  have ad_cube_apply_eq_ad_apply : f ^ n + algebraic_relation_of_cofinite_specializations Ω ν * g ∈ V.A Ω f := hR.le (R.add_mem (hR.ge m1) (hR.ge dot_product_singleton_words))
  generalize f ^ n + algebraic_relation_of_cofinite_specializations Ω ν * g = f' at *
  have eA : V.A Ω f' = V.A Ω f := by simp only [ResidueValuationFamily.A, p1]
  refine (finsum_congr_on_predicates (fun x hx => ⟨fun h => ⟨(p1 x).2 h.2.1, h.2.2 f' ad_cube_apply_eq_ad_apply⟩, fun h => ?_⟩)
    fun _ _ _ => rfl).trans ((hF L Ω F b S V hb hV f' a (V.ev β f') hf' h1).trans (finsum_congr_on_predicates
      (fun γ hγ => ⟨fun h => ?_, fun h => ⟨(p2 γ).2 h.2.1, (h.2.2 f' ad_cube_apply_eq_ad_apply).symm⟩⟩) fun _ _ _ => rfl))
  · obtain ⟨γ, hγ⟩ := (int_109 L Ω F b S V hb hV f' hf').1 x h.1 (hb.dir_103 h.2)
    have c1 : V.SubspaceDivisorData b f γ x := ⟨(p2 γ).1 hγ.1, (p1 x).1 h.1, eA ▸ hγ.2.2⟩
    have h2 : x.val a = 0 := by_contra fun h2 => (or_self_iff.1 hx) ((x.value_ne_zero_iff_order_eq_zero hC a0 (ha.1 x c1.2.1)).1 h2)
    exact (ch.saturation_of_divisor_data γ β x c1).2 (reciprocal_affine_charts_symm (admissible_polynomial_family_estimate γ c1.1 (hb.eq_of_square_corner_bounds (c1.2.2 a ha) (by simp [h2]))
      (hb.eq_of_square_corner_bounds (c1.2.2 f' ad_cube_apply_eq_ad_apply) h.2)))
  · have h2 := (p2 γ).1 h.1
    exact admissible_polynomial_family_estimate γ h2 (by_contra fun h3 => (or_self_iff.1 hγ) ((γ.2.value_ne_zero_iff_order_eq_zero hC (tendsto_inv_pow_at_top_zero _) (ch.reg a ha _ h2)).1 h3)) h.2

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
