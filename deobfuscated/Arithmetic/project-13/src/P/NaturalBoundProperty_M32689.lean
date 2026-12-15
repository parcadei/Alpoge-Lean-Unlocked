import P.PrimeResidueOfResidueMeasure_M44110
import P.DistNormalizeLeOfZero_M88122
import P.ExistsThresholdForLogBound_M45441
import P.CompactChartDensityGluing_M69642

namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.modular_solution_condition
open Ari_102 w_arith.E w_arith.E.SubmoduleLimitModel MetricCone

theorem natural_bound_property : modular_solution_of_modulus_and_reduction := by
  intro _ _ h_loc_11879 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' h_loc_23892 h_arg_6779 hF hcard
  have h2 := (h_loc_11879 S Z a b y y' e e' p m m' m'' hy hy' h_loc_23892 h_arg_6779 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have h_ne_zero_258 : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have h_le_2407 : 0 ≤ S.prime_density_constant := by
    have hD : 0 ≤ S.auxiliary_matrix_minor := (d.degree_nonneg_of_rank_zero h_loc_23892.1).trans h_loc_23892.2.2
    unfold ThresholdIndexedPath.prime_density_constant
    exact div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.inv_sq_pos.le
  have h_loc_22616 := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have h_loc_15922 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have height_bound_prod : |y.mul_volume_ball_le_lintegral_of_circle_average * y'.mul_volume_ball_le_lintegral_of_circle_average| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul h_loc_22616 h_loc_15922 (abs_nonneg _) ((abs_nonneg _).trans h_loc_22616)
  rw [Mri_100.bilinear_form_centered (show Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp height_bound_prod
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.modular_solution_condition
