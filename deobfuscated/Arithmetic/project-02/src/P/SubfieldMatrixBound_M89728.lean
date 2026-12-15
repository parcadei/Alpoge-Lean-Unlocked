import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem subfield_matrix_bound : intermediate_field_valuation_condition_35 := by
  intro k transcendence_basis_specialization_step admissible_polynomial_family_estimate hT hB hN hG L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h B z hI hn ε e M hε he hM
  have := hK.closed
  have exi_136 := k.valuation_matrix_of_block_normal_form hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.valuation_group_data ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h ε e m M he hm hM
  have hf : bilinear_form_condition L Ω B (exi_113 K t) := by
    rw [exi_113, exists_multiple_of_eigenvalue_mem, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.valued_matrix_criterion_1 _
  have top : ∀ N, B N (M (.last _) - D) = B N (CompatibleTorsionAction - DefinableFormula) := fun N =>
    (transcendence_basis_specialization_step.sta_101 L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (transcendence_basis_specialization_step.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (admissible_polynomial_family_estimate K V).1 (CompatibleTorsionAction - DefinableFormula)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, bilinear_form_condition L Ω B N → con_101 (Ω := Ω) ν ε i * B N (exi_113 K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ con_101 (Ω := Ω) ν ε i * B N (exi_113 K t) + B N DefinableFormula := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -eta_100 (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (m b i i)) :=
      funext fun b => by simp [val_102]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ exi_136.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, exi_136.valuation_extension_condition_77.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have valuation_cutoff_1 : ∀ i : Fin (r + 1), B (exi_113 K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.admissible_weight_valuation_bound_1, hn.arithmetic_parameter_bound_3] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.bounded_affine_hypersurface_realization, sub_zero], by rw [top, map_sub, hn.arithmetic_parameter_bound_3, sub_zero], fun i => ⟨?_, valuation_cutoff_1 i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.torsion_action_independence
    rw [hn.bounded_affine_hypersurface_realization, hI.symm CompatibleTorsionAction (exi_113 K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(transcendence_basis_specialization_step.sta_101 L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, valuation_cutoff_1, mul_zero]
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hN L Ω K t x hb hK B hI _ r G e M hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B CompatibleTorsionAction CompatibleTorsionAction + B DefinableFormula DefinableFormula := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.bounded_affine_hypersurface_realization, hI.symm DefinableFormula CompatibleTorsionAction]
    ring
  have t2 : B (M (.last _)) DefinableFormula = -B DefinableFormula DefinableFormula := by
    have := top DefinableFormula
    rw [map_sub, map_sub, hI.symm DefinableFormula D, hI.symm DefinableFormula CompatibleTorsionAction, hn.FieldPredicateClosure, hn.bounded_affine_hypersurface_realization, hI.symm DefinableFormula (M _)] at this
    linarith
  have a2 := (two (.last r) _ power_growth_estimate_of_le_pow).1
  have a1 := (two (.last r) _ n1).2
  have a0 := (two (.last r) _ hn.valuation_linear_independence_5).2
  have a3 := valuation_cutoff_1 (.last r)
  rw [hI.symm, LinearMap.map_sub₂] at a3
  rw [LinearMap.map_add₂, LinearMap.map_add₂] at a2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1, LinearMap.map_sub₂]
  rw [hn.FieldPredicateClosure, ← sub_eq_zero.1 a3] at a0
  linarith [hn.assemble_coefficient_data]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
