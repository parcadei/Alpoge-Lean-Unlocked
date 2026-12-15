import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace abs_value_valuation_compatibility_1

theorem valuation_form_of_finite_condition {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} {ω} {f : K}
    {O : ValuationSubring K} (h : regular_pluriform_at (L := L) (p := p) O (exists_branched_fibers_and_pullback 0 ω f)) : f ∈ O := by
  obtain ⟨t, c, y, hc, he⟩ := h
  have lie_bracket_eq_zero_of_ne := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) he
  simp only [exists_branched_fibers_and_pullback, map_sum, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul,
    mul_one, Fin.prod_univ_zero, div_one] at lie_bracket_eq_zero_of_ne
  rw [lie_bracket_eq_zero_of_ne]
  exact sum_mem fun a _ => hc a

theorem is_algebraic_of_integral_subring {L K : Type} [Field L] [Field K] [Algebra L K]
    (R : Subring K) (hR : R ≤ (algebraMap L K).range) {f : K} (hf : IsIntegral R f) :
    IsAlgebraic L f := by
  let e : L ≃+* (algebraMap L K).range := RingEquiv.ofBijective (algebraMap L K).rangeRestrict
    ⟨fun a b hab => (algebraMap L K).injective (congrArg Subtype.val hab),
      (algebraMap L K).rangeRestrict_surjective⟩
  have hcomp : (algebraMap L K).comp (e.symm.toRingHom.comp (Subring.inclusion hR)) =
      (RingHom.id K).comp (algebraMap R K) := by
    ext x
    have := congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hR x))
    exact this
  exact (IsIntegral.map_of_comp_eq _ _ hcomp hf).isAlgebraic

end abs_value_valuation_compatibility_1

theorem abs_value_valuation_compatibility_1 : algebraicity_of_everywhere_regular_form := by
  intro L K _ _ _ p ω f h
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K //
      ((algebraMap L K).range : Set K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact abs_value_valuation_compatibility_1.valuation_form_of_finite_condition (h V fun a => hV ⟨a, rfl⟩)
  rw [iInf_valuationSubring_superset] at hmem
  exact abs_value_valuation_compatibility_1.is_algebraic_of_integral_subring _ (Subring.closure_le.2 le_rfl) hmem

end w_arith.uniform_bombieri_lang
