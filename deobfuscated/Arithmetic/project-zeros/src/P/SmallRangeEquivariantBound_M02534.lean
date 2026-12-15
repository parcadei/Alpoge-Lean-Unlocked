module

public import P.RationalScaleComparison_M97129
public import P.WeightedFiberComparison_M05796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.LocalFieldMeasures.NumberFieldMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem small_range_equivariant_bound {m q n : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) (hn : n ≤ m) {valuation_filtration_piece block_fractional_action e₁ τ₁ ε₁ : ℝ}
    (J : ∀ τ : L ≃ₐ[ℚ] L, w.EquivariantApproximation sc.ω τ q n (a τ) valuation_filtration_piece block_fractional_action e₁ τ₁ ε₁)
    (hst : ∀ τ, nonnegative_function_family_bound n (a τ)) (he₁ : e₁ ≤ 1) {G' : ℝ} (hG : sc.G ≤ G') (hΛ : (G' / sc.e) ^ 20 ≤ sc.ω.Λ)
    (hR : valuation_filtration_piece ≤ G') (h_loc_7283 : block_fractional_action ≤ G') (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    (hX : siegel_uniformization_1 X)
    (h_loc_11213 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_lift_condition_1 P n τ₁ E (w.conjugate_integer_family τ X)) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ fun τ => (J τ).Y X) (R.pow_100 a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * exists_uniform_approximation_exponent (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  have hmono : ∀ {x : w.W.M.F} {e : ℝ}, w.WeightedFiberEstimate x sc.G sc.G e → w.WeightedFiberEstimate x G' G' e := fun h =>
    com_125.Field.Quantitative_1.FlatUltrafilterModel.WeightedFiberEstimate.mono (h := h) (hR := hG) (hB := hG) (he := le_rfl)
  let sc' : RationalUltrascale := { sc with G := G', cubic_splitting_bound := sc.cubic_splitting_bound.trans hG, bound_trans_eq := hΛ }
  let R' : EquivariantArithmeticFamily w sc' c B :=
    { pow_100 := R.pow_100
      eqv := fun ha hq => R.eqv ha hq
      preserved_under_nonneg_shift := fun X ha hq hX => R.preserved_under_nonneg_shift X ha hq hX
      fix := fun X ha hq hX => R.fix X ha hq hX
      approx := fun X ha hq hX => hmono (R.approx X ha hq hX)
      zero := R.zero
      parameter_estimate := fun m a q _ X κ hν ha hq hX hκ => by
        have h := R.parameter_estimate m a q X κ hν ha hq hX hκ
        unfold com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_approximation_condition at h ⊢
        exact ⟨h.1, hmono h.2.1, h.2.2⟩ }
  exact R'.bounded_weight_approximation_bound hc ha hq hn J hst he₁ hR h_loc_7283 hε hX h_loc_11213

end ExtendedRiemannHypothesis_1.LocalFieldMeasures.NumberFieldMeasure_2

end
