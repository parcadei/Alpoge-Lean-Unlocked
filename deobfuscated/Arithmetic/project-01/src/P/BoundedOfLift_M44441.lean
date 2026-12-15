module
public import P.AlgOfSizeMono_M46691
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}
private theorem bounded_of_lift {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 s P) (hst : s ≤ t) : Bounded_1 t P :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

theorem WeightedGeneratorSizeBound.mono {P : WeightedGenerators g M} {s t : ℕ} (h : WeightedGeneratorSizeBound P s) (hst : s ≤ t) :
    WeightedGeneratorSizeBound P t := by
  refine ⟨h.level.trans hst, ?_, fun y => (h.weight y).trans hst, fun y => ?_, ?_⟩
  · obtain ⟨τ, hτ, y, hy, h1, h2, h3⟩ := h.sized
    exact ⟨τ, hτ, y, hy, h1.trans hst, h2.trans hst, fun l =>
      (h3 l).imp fun H hH => ⟨hH.1, bounded_of_lift hH.2.1 hst, hH.2.2⟩⟩
  · obtain ⟨q, hq, hb, hm⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hst, fun k => bounded_of_lift (hb.2 k) hst⟩, hm⟩
  · obtain ⟨n, hn, hns, h1, h2⟩ := h.filtered_piece_le_homogeneous_image
    exact ⟨n, hn, hns.trans hst, h1, h2⟩

theorem polynomial_derivation_rank : polynomial_derivation_rank_condition := by
  intro hF G G' hL hT g M s hlo_168 hs hw
  obtain ⟨P, hP⟩ := exists_homogeneous_chart_system hL.1 hT hF hlo_168 hs hw
  exact ⟨P, hP.mono (hL.le le_rfl (by norm_num))⟩

end w_arith.AbelianHeights_1.PolynomialRelations_11
