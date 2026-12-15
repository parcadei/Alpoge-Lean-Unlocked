import P.TendstoOfFlatValuationTransfer_M08963
import P.ExistsIntegralPolynomialSimpleRoot_M34790

noncomputable section

namespace w_arith.ValuativeSubspaces.dedekind_arithmetic_condition

open IntermediateFieldIndependence_2 IntermediateField Module Set
open scoped NNReal Classical

theorem valuation_on_intermediate_field_2 : valuation_residue_condition := by
  rintro ad F M _ _ _ _ ⟨L, Ω, _, _, _, t, i, hb, hi, rfl⟩
  have hM := ad.mean L Ω t hb
  have hs := fun A : Finset M => (dyadic_derivation_condition.FieldGeneratorHeight.exists_integral_polynomial_simple_root hM i A).1
  refine ⟨fun A B S h => ?_, fun A B ⟨f, pair_eq_code_of_equality, hf⟩ => ?_⟩
  · refine Eq.trans (congrArg mul_volume_ball_le_lintegral_of_circle_average (funext fun b => ?_)) (hM.valuation_extension_condition_77.add _ _ (hs A) (hs B))
    exact congrFun h (b.1.comap i)
  · have h0 := (map_ne_zero i).2 pair_eq_code_of_equality
    obtain ⟨h1, h2⟩ := hM.product _ h0
    refine (hM.valuation_extension_condition_77.mono hM.both (hs A) (hM.map₂ (· + ·) _ _ (by simp) (hs B) h1) fun b => ?_).trans
      ((hM.valuation_extension_condition_77.add _ _ (hs B) h1).trans (by rw [h2, add_zero, ht])).le
    have h3 := hf (b.1.comap i) fun c hc => by
      obtain ⟨l, hl⟩ := hi c
      rw [Valuation.comap_apply, hl]
      exact b.2.1 l fun e => hc (by simpa [e] using hl)
    have h4 : Real.log (b.1 (i f)) ≤ is_algebraic_of_mem_adjoin_1 id B (b.1.comap i) - is_algebraic_of_mem_adjoin_1 id A (b.1.comap i) :=
      (Real.log_le_iff_le_exp (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h0)))).2 h3
    change is_algebraic_of_mem_adjoin_1 id A (b.1.comap i) ≤ is_algebraic_of_mem_adjoin_1 id B (b.1.comap i) + -Real.log (b.1 (i f))
    linarith

end w_arith.ValuativeSubspaces.dedekind_arithmetic_condition
