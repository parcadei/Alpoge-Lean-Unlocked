import P.ValuativeMatrix_M72626
import P.AffineChartOfStalkCondition_M01723

namespace w_arith.FixedDegree_1
open Fintype (card)

namespace bounded_valuation_weight_enumeration

private def relation_of_nonmembership {s r W : ℕ} (c : VariableIndex.finite_pattern_type s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem exists_limit_model_of_coprime_sequences {s r W : ℕ} (κ : ValuativeRankOneBounds (Fin s ⊕ Fin r)) (hκ : κ.valuation_weight_bound W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : VariableIndex.finite_pattern_type s r W, c.affine_chart_of_stalk_condition = κ ∧ relation_of_nonmembership c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have parabolic_lie_automorphism_exp_of_nilpotent_ad : VariableIndex.finite_pattern_type.place_degree_bound
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : VariableIndex.finite_pattern_type s r W) = κ.e := by
      funext l
      simp only [VariableIndex.finite_pattern_type.place_degree_bound]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [VariableIndex.finite_pattern_type.affine_chart_of_stalk_condition, VariableIndex.finite_pattern_type.kind, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [relation_of_nonmembership]

end bounded_valuation_weight_enumeration

theorem arithmetic_polynomial_estimate_holds : bounded_valuation_weight_enumeration := by
  intro s r K W hs hK hW
  refine ⟨VariableIndex.finite_pattern_type s r W, inferInstance, VariableIndex.finite_pattern_type.affine_chart_of_stalk_condition,
    bounded_valuation_weight_enumeration.relation_of_nonmembership, VariableIndex.card_pattern_le_pow hs hK hW,
    VariableIndex.finite_pattern_type.chart_pattern_weight_bound, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := bounded_valuation_weight_enumeration.exists_limit_model_of_coprime_sequences κ hκ τ
  exact ⟨c, hc, hτ⟩

end w_arith.FixedDegree_1
