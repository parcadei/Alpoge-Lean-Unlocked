import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.CommonDenominatorNonzero_M39109

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.AnalyticRegularity

theorem unit_sphere_analytic_bound (hL : matrix_analyticity_hypothesis) (hG : analytic_differential_hypothesis_1) (h_loc_12706 : PrimeFamilyEstimates) {N : ℕ} {X : ℂ → Space_1 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, exists_bounded_radical_certificate (X z) = 1) : ∀ z ∈ closedBall (0 : ℂ) 1, exists_bounded_radical_certificate (X z) ≤ 1 := by
  have hpos : ∀ y : Space_1 N, y ≠ 0 → 0 < exists_bounded_radical_certificate y := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have exh_100 : ∀ y : Space_1 N, y ≠ 0 → ContDiffAt ℝ 2 (fun w : Space_1 N => Real.log (exists_bounded_radical_certificate w)) y := by
    intro y hy
    have hn : ContDiff ℝ 2 (exists_bounded_radical_certificate : Space_1 N → ℝ) := by
      unfold exists_bounded_radical_certificate
      exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact (Real.contDiffAt_log.mpr (hpos y hy).ne').comp y hn.contDiffAt
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => Real.log (exists_bounded_radical_certificate (X t))) z := by
    intro z hz
    exact (exh_100 (X z) (h0 z hz)).comp z ((hX z hz).restrictScalars.contDiffAt)
  have h_loc_1296 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ mem_weight_subgroup_of_block_diagonal (fun t => Real.log (exists_bounded_radical_certificate (X t))) z 1 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h := hL.2.1 ℂ (Space_1 N) (fun w => Real.log (exists_bounded_radical_certificate w)) X z 1 (exh_100 (X z) (h0 z hz')) (hX z hz')
    rw [show (fun t => Real.log (exists_bounded_radical_certificate (X t))) = (fun w => Real.log (exists_bounded_radical_certificate w)) ∘ X from rfl, h]
    have hg := ((h_loc_12706 N 0).2 (X z) (h0 z hz')).2 (fderiv ℂ X z 1)
    rw [hg.1]
    exact hg.2.1
  have hM : ∀ z ∈ sphere (0 : ℂ) 1, Real.log (exists_bounded_radical_certificate (X z)) ≤ 0 := by
    intro z hz
    rw [h1 z hz, Real.log_one]
  intro z hz
  have h := AnalyticFunction.closed_ball_bound_of_sphere_bound hL hG hu h_loc_1296 hM z hz
  by_contra hc
  exact absurd h (not_le.mpr (Real.log_pos (not_le.mp hc)))

end w_arith.Hyperbolic_1.AnalyticRegularity
