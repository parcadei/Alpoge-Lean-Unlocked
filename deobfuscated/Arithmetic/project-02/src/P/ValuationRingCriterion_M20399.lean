import P.GradedOperatorExpansion_M36065
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem valued_embedding_agreement_symm {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S S' : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S}
    {M' : AnalyticLocalSection Ω F S'} {e : S.monodromy_comparison_condition ≃ S'.monodromy_comparison_condition} (h : M.ValuedEmbeddingAgreement M' e) : M'.ValuedEmbeddingAgreement M e.symm := by
  intro β'
  obtain ⟨β, rfl⟩ := e.surjective β'
  rw [e.symm_apply_apply]
  exact ⟨(h β).1.symm, fun f hf => ⟨((h β).2 f ((h β).1 ▸ hf)).1.symm, ((h β).2 f ((h β).1 ▸ hf)).2.symm⟩⟩

theorem valuation_ring_criterion : ring_structure_condition := by
  intro G K hS h_le_2281 L Ω F _ _ _ _ _ _ t hB X b
  have hC := G.has_100
  have hR := G.valuation_group_data.mean L Ω t hB
  have mat_110 : ∀ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), LocalSectionSlopeCondition b.1 M → ∀ (S' : FiniteFieldFamily L) (M' : AnalyticLocalSection Ω F S'), LocalSectionSlopeCondition b.1 M' →
      ∀ e, M.ValuedEmbeddingAgreement M' e → ∀ γ x, M'.Over x (e γ) → M.Over x γ := by
    intro S M hM S' M' hM' e he γ x hx
    by_contra hn
    obtain ⟨δ, hδ⟩ := e.surjective (S'.adj_100 (e γ))
    obtain ⟨a, a1, a2, a3, le_one_sub_inv_mul⟩ := hS L Ω F t hB X b S M hM (M.sp x) γ {δ} (fun h => hn (h ▸ M.over_specialization x))
      fun h => hn (h ▸ M.over_transform_iff.mpr (M.over_specialization x))
    have distinguished_submodule : a ∈ M'.Pol_101 (e γ) := by
      refine ⟨fun y hy => ?_, (he γ).1 ▸ a1 _, by rw [← hδ, (he δ).1]; exact a1 _⟩
      obtain ⟨ε, h1, h2⟩ := h_le_2281 L Ω F t hB X b S M hM S' M' hM' e he y
      refine (a2 ε ?_).1 y h1
      rcases M'.prime_extension_unique hy h2 with h | h
      · exact .inr (.inr (.inr (e.injective h)))
      · exact .inr (.inl (Finset.mem_singleton.mpr (e.injective (h.trans hδ.symm))))
    have v1 := ((K.fill L Ω F t hB X b S M hM).value _ a (a2 _ (.inr (.inr (.inl rfl))))).2 x (M.over_specialization x)
    have v2 := ((K.fill L Ω F t hB X b S' M' hM').value _ a distinguished_submodule).2 x hx
    rw [((he γ).2 a (a1 _)).2, le_one_sub_inv_mul, map_one] at v2
    rw [a3, map_zero, sub_zero, x_loc_7.valuation_eq_one_of_sub_one_lt_one_3 _ v2] at v1
    exact lt_irrefl _ v1
  intro S M hM S' M' hM' e he
  have exists_invariant_of_bounded_degree : ∀ β x, M'.Over x (e β) ↔ M.Over x β := fun β x => ⟨mat_110 S M hM S' M' hM' e he β x, fun h =>
    mat_110 S' M' hM' S M hM e.symm (valued_embedding_agreement_symm he) (e β) x (by rwa [e.symm_apply_apply])⟩
  intro β
  have op : e (S.adj_100 β) = S'.adj_100 (e β) := by
    obtain ⟨x, hx⟩ := (K.fill L Ω F t hB X b S M hM).exists_strip_exp_power β
    have h1 := (exists_invariant_of_bounded_degree β x).mpr hx
    rcases M'.prime_extension_unique h1 ((exists_invariant_of_bounded_degree _ x).mpr (M.over_transform_iff.mpr hx)) with h | h
    · obtain ⟨δ, hδ⟩ := e.surjective (S'.adj_100 (e β))
      rcases M.prime_extension_unique hx ((exists_invariant_of_bounded_degree δ x).mp (hδ ▸ M'.over_transform_iff.mpr h1)) with h' | h'
      · rw [h, ← hδ, h']
      · rw [← hδ, h']
    · exact h
  refine ⟨exists_invariant_of_bounded_degree β, op, ?_⟩
  have x1 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have deformed_anticommutator := (K.coord L Ω F t hB X b S' M' hM' (e β)).2.2.1
  rw [(he β).1] at deformed_anticommutator
  unfold AnalyticLocalSection.sum_nat_abs_coeff_le
  rw [← op, (he (S.adj_100 β)).1]
  by_cases hβ : β ∈ S.filtration_data_of_injective_cast
  swap
  · rw [S.not_mem_iff_fixed.mp hβ, x1, deformed_anticommutator]
  have hβ' : e β ∈ S'.filtration_data_of_injective_cast := S'.mem_moved_set_iff_1.mpr fun h => S.mem_moved_set_iff_1.mp hβ (e.injective (op.trans h))
  have nz : ∀ {a}, M.v β.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hV := hM.toCompatibleValuationReductions
  have u1 : M.v β.1 (M'.par (e β) / M.par β) = 1 := by rw [map_div₀, x1, deformed_anticommutator, div_one]
  have mem_subfield_of_algebraic_sequence := (hV.valuation_eq_one_iff_red_ne_zero u1.le).mp u1
  have triple_sub_one_mul_eq_zero : β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (M'.par (e β) / M.par β)) = 0 := by
    rw [hV.reduction_div_of_unit deformed_anticommutator.le x1, β.2.ord_div hC.intermediate_field_polynomial_condition_holds_6 ((hV.valuation_eq_one_iff_red_ne_zero deformed_anticommutator.le).mp deformed_anticommutator) ((hV.valuation_eq_one_iff_red_ne_zero x1.le).mp x1),
      ← ((he β).2 _ deformed_anticommutator.le).1, (hM'.par _).2.1, (hM.par β).2.1, sub_self]
  have analytic_at_of_local_condition := (β.2.value_ne_zero_iff_order_eq_zero hC mem_subfield_of_algebraic_sequence (.inr triple_sub_one_mul_eq_zero.ge)).mpr triple_sub_one_mul_eq_zero
  have l1 := β.2.vanishing_order_sub_value hC (a := M.red β.1 (M'.par (e β) / M.par β)) (.inr triple_sub_one_mul_eq_zero.ge)
  generalize β.2.val (M.red β.1 (M'.par (e β) / M.par β)) = l at analytic_at_of_local_condition l1
  have lb := b.modular_multiplier_eq_one (inv_ne_zero analytic_at_of_local_condition)
  have one := K.unit L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (M'.par (e β) / M.par β)) (fun x hx => by
    rw [Algebra.smul_def, x.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition ((map_ne_zero _).mpr (inv_ne_zero analytic_at_of_local_condition)),
      x.ord_div hC.intermediate_field_polynomial_condition_holds_6 (nz deformed_anticommutator) (nz x1), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx,
      (K.clear L Ω F t hB X b S' M' hM' _).2.1 hβ' x ((exists_invariant_of_bounded_degree β x).mpr hx), sub_self])
    (by rw [hV.valuation_smul, lb, u1, one_mul]) (by
      have := β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (β.2.constant_regular_at_place hC.field_algebra_condition l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ analytic_at_of_local_condition, map_one, ← hV.reduction_smul_1 lb.le u1.le] at this)
  have w := one.valuation_eq_one_of_one
  rw [hV.valuation_smul, lb, one_mul, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).mpr (nz x1))] at w
  rw [w]

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
