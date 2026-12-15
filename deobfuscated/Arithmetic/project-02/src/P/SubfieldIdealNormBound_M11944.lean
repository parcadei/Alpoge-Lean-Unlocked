import P.IsDedekindOrder_M64888
import P.SubmoduleDimensionBoundOfSpan_M23550

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.Data_1.AdmissibleScale
open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem subfield_ideal_norm_bound : dedekind_number_field_condition_51 := by
  intro T
  refine ⟨fun g => ⌈(2 * g - 2 : ℝ) * (4 * ((2 * 2 - 1) * (g - 1)) + 5 : ℕ)⌉₊, by fun_prop, fun g => ?_⟩
  have hA := Loc.ExplicitConstantsForm_1.finite_index_bound_of_inequality T g
  obtain ⟨A, eA⟩ : ∃ A, A = (2 * g - 2 : ℝ) * (4 * dim g 2 + 5 : ℕ) := ⟨_, rfl⟩
  dsimp only
  rw [← eA] at hA ⊢
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h_loc_24669, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.homogeneous_derivation_estimate κ.coordinate_degree_card_pos
    κ.alpha_nonneg κ.alpha_le_one hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h_loc_24669, h4.trans ?_⟩
  rw [exponent_vector_bound.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

end w_arith.EffectiveForm_1
