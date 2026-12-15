module

public import P.IndependentSumReductionBound_M30018

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.BlockWeightSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform ExtendedRiemannHypothesis_1.BlockNormalForm

theorem weighted_family_estimate (w : com_125.FlatUltrafilterModel) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M m) (R : ℕ) (hR : ∀ u, D.R u = R)
    (X : Fin m → w.A.M.F) (t : Fin m → ℝ≥0) (ht : ∀ u, 1 ≤ t u) (ρ B o : Fin m → ℝ)
    (hX : ∀ u, w.WeightedFiberEstimate (X u) (ρ u) (B u) (o u)) (h_loc_2028 : ∀ u, t u * (ρ u + o u) + 4 ≤ R)
    (hz : ∀ u, D.z u = weighted_atlas_transform.filtration_eq_self_of_bounded R (t u • X u)) :
    ∃ D' : weighted_atlas_transform.Data_1 w.A.M m, D'.g = D.g ∧ D'.R = D.R ∧ (∀ u, w.A.type_a_weight_parity_condition (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ t u * B u) ∧ (∀ u, dist (D'.z u) (t u • X u) ≤ t u * o u + 4) ∧
      ∀ p : ℚ × ℚ, p ≠ 0 → dist (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) ≤ ∑ u, (3 * (t u * o u) + 10) := by
  have hs := fun u => NonnegativeMeasureBounds_2.independent_sum_reduction_bound (hX u) (ht u) (h_loc_2028 u)
  choose z hzI h_loc_4881 h_loc_5154 h_diff_64 hzi using hs
  have hint : ∀ u, weighted_atlas_transform.is_bounded_integral_filtration (z u) (D.R u) := fun u => by rw [hR u]; exact hzI u
  let D' : weighted_atlas_transform.Data_1 w.A.M m := ⟨D.g, D.det, D.exists_uniform_weight_relation, z, D.R, hint⟩
  have hg : D.g = D'.g := rfl
  refine ⟨D', rfl, rfl, h_loc_4881, h_loc_5154, h_diff_64, ?_⟩
  intro p hp
  refine (weighted_atlas_transform.dist_eval_le_sum_dist D D' hg p hp).trans (Finset.sum_le_sum fun u _ => ?_)
  show dist (D.z u) (z u) ≤ _
  rw [hz u, dist_comm]
  exact hzi u

end ExtendedRiemannHypothesis_1.BlockNormalForm.BlockWeightSums
