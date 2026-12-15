module
public import P.ProductBoxFamily_M54296
public import P.LargeScaleUniformEstimate_M53687
import P.ExistsWeightApproximation_M67128
import P.DistResidueMapLe_M30227
import P.LocalizedIndicatorWeightSubEq_M07097
import P.MatrixFamilyPairingComm_M10674
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.DistNormalizeLeOfZero_M88122
import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.NonnegativeMeasureBounds_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

private theorem weight_bound_eq_self {w : com_125.FlatUltrafilterModel} {u : w.A.M.F} {R : ℕ} (hu : filtration_level_condition u (R : ℝ)) :
    u.prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply Mri_100.ext
  funext a
  rw [Mri_100.truncated_filtration_step]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

private theorem filtration_error_le_succ {w : com_125.FlatUltrafilterModel} {u x : w.A.M.F} {R : ℕ} (hu : weighted_atlas_transform.is_bounded_integral_filtration u R) {e : ℝ}
    (h_loc_24253 : dist u x ≤ e) : dist u (weighted_atlas_transform.filtration_eq_self_of_bounded R x) ≤ e + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have projection_relations_vanish : dist (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R x) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist u (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ e := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul u x
    rw [weight_bound_eq_self (com_125.filtration_level_of_bounded_integral hu)] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans h_loc_24253
  linarith [dist_triangle u (x.prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R x)]

theorem independent_sum_reduction_bound {w : com_125.FlatUltrafilterModel} {x : w.A.M.F} {ρ B o : ℝ} (h : w.WeightedFiberEstimate x ρ B o) {t : ℝ≥0} (ht : 1 ≤ t)
    {R : ℕ} (hR : t * (ρ + o) + 4 ≤ R) :
    ∃ z : w.A.M.F, weighted_atlas_transform.is_bounded_integral_filtration z R ∧ w.A.type_a_weight_parity_condition z ∧ w.d.D z ≤ t * B ∧ dist z (t • x) ≤ t * o + 4 ∧
      dist z (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ≤ 3 * (t * o) + 10 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  obtain ⟨y, hy, hyx⟩ := h
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have exc_101 : (0 : ℝ) < t := by linarith
  have ho : 0 ≤ o := dist_nonneg.trans hyx
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg exc_101.le ho
  have h_loc_24773 : (t : ℝ) * ρ + 2 * 1 ≤ R := by
    have := mul_add (t : ℝ) ρ o
    linarith
  obtain ⟨u, hfin, h_loc_2841, hD, hdist, -⟩ := IsRat.modular_transition w.exists_bihomogeneous_coordinates (hy.smul w.exists_bihomogeneous_coordinates t) (δ := 1)
    (R' := (R : ℝ)) one_pos h_loc_24773
  have hz : weighted_atlas_transform.is_bounded_integral_filtration u R := by
    obtain ⟨hs, hr⟩ := h_loc_2841
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R : ℝ) + 1) (by linarith)
  have h_loc_19040 : dist u (t • x) ≤ t * o + 2 := by
    have h1 : dist (t • y) (t • x) ≤ t * o := by
      rw [MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hyx t.2
    linarith [dist_triangle u (t • y) (t • x)]
  have hint := filtration_error_le_succ hz h_loc_19040
  exact ⟨u, hz, hfin, hD, by linarith, by linarith⟩

end ExtendedRiemannHypothesis_1.BlockNormalForm.NonnegativeMeasureBounds_2
