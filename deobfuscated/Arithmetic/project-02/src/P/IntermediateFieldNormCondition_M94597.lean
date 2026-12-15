import P.IsDedekindOrder_M64888
import P.ExistsSimultaneousValuationWitness_M89388

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.Data_1.AdmissibleScale
open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem intermediate_field_norm_condition_1 : ideal_residue_condition_1 := by
  intro ⟨c₁, t₁, hN⟩ hL ⟨c₂, c₃, t₂, t₃, hS⟩ ⟨c₄, t₄, hF⟩
  refine ⟨fun p => c₂ (p.1, p.2, 7, 17), fun p => c₃ (p.1, p.2, 7, 17), fun p => c₄ (p.1 + p.2.1 + 7 + 17 + c₁ p.1 +
    c₂ (p.1, p.2.1, 7, 17) + (c₂ (p.1, p.2.1, 7, 17) + 1) ^ 2 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1,
    c₃ (p.1, p.2.1, 7, 17), p.2.2.2.2.2), by fun_prop, by fun_prop, by fun_prop, fun g n hg => ?_⟩
  obtain ⟨N, A₀, lie_adjoint_matrix, eA, hA₀, hSt⟩ := hS g n 7 17 hg (by norm_num) (by norm_num)
  refine ⟨7, 17, N, A₀, lie_adjoint_matrix, eA, by norm_num, by norm_num, by decide, ?_⟩
  intro F K _ _ _ _ _ _ C h_loc_8429
  obtain ⟨L, X, s, b, e, hX, h_loc_22687⟩ := hSt F K C h_loc_8429
  have h_cont_47 : InvariantPairApproximation X s 1 ((N + 1) ^ 2) := (eventual_invariant_pair_approximation hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_cont_47).1 h_loc_8429 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_cont_47).2 f hf
  refine ⟨X, s, b, e, V, h_loc_22687, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T int_109 => (hV.2 E T int_109).2.ge⟩, ?_⟩
  intro J m hm r n' a p u ha hu ε hε
  obtain ⟨A₂, e₂, key⟩ := hF g n 7 17 (c₁ g) N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ (hN g) hm hε a ha
  dsimp only
  rw [← lie_adjoint_matrix, ← eA, ← e₂]
  exact key F K C L X b e r u f Z V hX le_rfl hV h_loc_22687.height hu

end w_arith.EffectiveForm_1
