module
public import P.FiniteMeasureScaleBounds_M03453
public import P.AnalyticBoundsWeightedProduct_M05874

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem operator_coordinate_weight_le_one (β : ℝ) (r : ℕ) (l : Fin (coordinates_of_weight_operator β r + 1)) : operator_coordinate_weight β r l ≤ 1 := by
  unfold operator_coordinate_weight
  refine div_le_one_of_le₀ ?_ (by positivity)
  unfold scale_threshold
  exact_mod_cast (show coordinates_of_weight_operator β r - (l : ℕ) + r ≤ coordinates_of_weight_operator β r + 2 * r by omega)

theorem analytic_matrix_bounds_estimate {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q : ℕ} [NeZero q]
    {y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {S Λ e : ℝ} (hΛ : 0 ≤ Λ) (he : 0 ≤ e)
    (h : dist_le_of_observable_family_close y S Λ e) :
    dist_le_of_observable_family_close (admissible_scale_preimage_shear (β := β) y) S ((coordinates_of_weight_operator β r + 1) * Λ) ((coordinates_of_weight_operator β r + 1) * e) := by
  have hl : ∀ l : Fin (coordinates_of_weight_operator β r + 1), dist_le_of_observable_family_close (Inv_100.smul (operator_coordinate_weight β r l) y) S Λ e := fun l => by
    have ht : ((operator_coordinate_weight β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast operator_coordinate_weight_le_one β r l
    exact analytic_matrix_bounds_mono (analytic_matrix_bounds_smul_1 _ h) (mul_le_of_le_one_left hΛ ht) (mul_le_of_le_one_left he ht)
  have hp := analytic_bounds_weighted_product hl
  push_cast at hp
  exact analytic_matrix_bounds_map_1 _ hp

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteProbability_1
