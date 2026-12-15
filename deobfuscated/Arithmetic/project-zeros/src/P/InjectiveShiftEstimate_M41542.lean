module

public import P.UpInjective_M45275
public import P.CartierImageOfWeightedFiber_M35879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem injective_shift_estimate {w : com_125.FlatUltrafilterModel} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {t : ℝ≥0} (ht : 1 ≤ t) {R' : ℕ} {y : Inv_100 w (Box q)} {R D o z S S₁ hle_112 : ℝ}
    (hr : FiniteIndexData.SeparatedScaleBounds S S₁ hle_112) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : cartier_image_condition y R D o)
    (hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * hle_112) + 4 ≤ R')
    (X₀ : characteristic_locus → Box q) (h_le_5730 : siegel_uniformization_1 X₀) :
    ∃ (dou_100 : Fin k → w.A.M.F) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (dou_100 v) R'), (∀ v, w.A.type_a_weight_parity_condition (dou_100 v)) ∧
      (∀ v, w.d.D (dou_100 v) ≤ t * (D + S₁ ^ 6 * Real.log S)) ∧
      (∀ v, dist (dou_100 v) (t • (e.int_100 (ν v) y).Y X₀) ≤ t * (o + 3 * hle_112) + 4) ∧
      ∀ pt : ℤ × ℤ, lattice_point_condition ν pt →
        cartier_image_condition (has_100 hν pt t R' fun v => e.int_100 (ν v) y) (R' / t + o + 3 * hle_112 + 5 / t)
          (w.d.D ((tra_117 hν dou_100 R' hz).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 3 * hle_112 + 10 / t) := by
  obtain ⟨dou_100, hzI, hfin, h_loc_9617, hdist, h_loc_11649⟩ := cartier_family_bound hk hν ht (R₀ := R')
    (z := fun v => e.int_100 (ν v) y) (fun v => integer_shift_box_bound e (ν v) hr hq hz hM hR hD h)
    (le_of_eq_of_le (by ring) hR') X₀ h_le_5730
  refine ⟨dou_100, hzI, hfin, h_loc_9617, hdist, fun pt exists_ad_nilpotent_eigenvector_of_row_pairings => ?_⟩
  have e1 : (R' : ℝ) / t + o + 3 * hle_112 + 5 / t = R' / t + (o + 3 * hle_112) + 5 / t := by ring
  rw [e1]
  exact h_loc_11649 pt exists_ad_nilpotent_eigenvector_of_row_pairings

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
