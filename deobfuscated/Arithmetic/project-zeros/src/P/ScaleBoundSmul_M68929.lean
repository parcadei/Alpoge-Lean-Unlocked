module

public import P.InvariantPairEstimate_M07945
public import P.DetOneFamilyEstimate_M26220
public import P.ExistsWeightApproximation_M67128
public import P.EqOfRatioCoordinates_M20194
public import P.EventuallyAvoidSmallDivisors_M72055
public import P.FinitePointModificationCongr_M12300
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.MatrixActionMemOfMapsLe_M07785
public import P.DistNormalizedEqAbsShift_M98400
public import P.PairingSingletonEqIntegral_M94734
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.DistNormalizeLeOfZero_M88122
public import P.ExistsUniformWeightPowerBound_M00188
public import P.BoundedFiltration_M26432
public import P.InfStepLeSumStep_M77897
public import P.ResidueWeightEqSucc_M71103
public import P.IndependentSumMatrixEstimate_M99878
public import P.AlgebraicIndependentOfAdjoinEqTop_M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixSeparation

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem scale_bound_smul {A : DenseRationalPlaceSystem} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : filtration_level_condition u (R / t)) : (t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = t • u := by
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Mri_100.ext
  funext a
  rw [Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ exc_101, neg_mul, div_mul_cancel₀ _ exc_101.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) exc_101

theorem dist_scaled_prime_weight_le {A : DenseRationalPlaceSystem} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : filtration_level_condition u (R / t)) (hud : dist u x ≤ o) : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [scale_bound_smul ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (t • u) (t • x)]

theorem scaled_filtration_error_le_one {A : DenseRationalPlaceSystem} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : filtration_level_condition u (R / t)) (hud : dist u x ≤ o) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := paired_integrals_unit A
  have projection_relations_vanish : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 := dist_scaled_prime_weight_le ht hu hud
  have h3 := dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • x)
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))]

theorem exists_weight_parity_element (w : com_125.FlatUltrafilterModel) {x u : w.A.M.F} (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) {t : ℝ≥0} (ht : 0 < t)
    {R : ℕ} {o e G D : ℝ} (hu : filtration_level_condition u (R / t)) (hud : dist u x ≤ o) (ha : w.WeightedFiberEstimate x G D e) :
    ∃ stable_under_fiber_extension : w.A.M.F, w.A.type_a_weight_parity_condition stable_under_fiber_extension ∧ weighted_atlas_transform.is_bounded_integral_filtration stable_under_fiber_extension (2 * R + 2) ∧ w.d.D stable_under_fiber_extension ≤ t * D ∧
      dist stable_under_fiber_extension (t • x) ≤ 2 + 2 * (t * e) + 4 * (t * o) := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  obtain ⟨a, h_mem_925, hae⟩ := ha
  have global_bound_of_local_estimates := IsRat.smul w.exists_bihomogeneous_coordinates h_mem_925 t
  have hc := IsRat.prime_weight_bound_of_uniform_estimate w.exists_bihomogeneous_coordinates global_bound_of_local_estimates (R : ℝ≥0)
  set y := (t • a).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) with hy
  have h_le_2940 : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ R := by
    have h1 := Mri_100.abs_coordinate_le_norm hm y
    have h2 := Mri_100.BoundedFiltration.exists_uniform_weight_power_bound (Mri_100.bounded_filtration_truncate (t • a) (R : ℝ≥0)) (by positivity) hm.le
    simp only [NNReal.coe_natCast] at h2
    linarith
  have hc' : IsRat w.d y.exists_maximal_ideal_of_valuation (2 * R) (t * D) := hc.mono (by simp only [NNReal.coe_natCast]; linarith)
    (by simp)
  obtain ⟨stable_under_fiber_extension, h_finite_105, h_arg_6654, h_mem_1693, h_arg_65, -⟩ :=
    IsRat.modular_transition w.exists_bihomogeneous_coordinates hc' (δ := 1) (R' := ((2 * R + 2 : ℕ) : ℝ)) one_pos (by push_cast; linarith)
  have hint : weighted_atlas_transform.is_bounded_integral_filtration stable_under_fiber_extension (2 * R + 2) := by
    obtain ⟨hs, hr⟩ := h_arg_6654
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 (((2 * R + 2 : ℕ) : ℝ) + 1) (by linarith)
  refine ⟨stable_under_fiber_extension, h_finite_105, hint, h_mem_1693, ?_⟩
  have hyx : dist y (t • x) ≤ t * e + 2 * (t * o) := by
    have h1 : dist y ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ dist (t • a) (t • x) :=
      by simpa using (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • a) (t • x)
    have h2 : dist (t • a) (t • x) ≤ t * e := by
      rw [Ari_102.MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hae t.2
    have h3 := dist_scaled_prime_weight_le ht hu hud
    linarith [dist_triangle y ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • x)]
  have h_loc_19430 : (t • x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, hx0, mul_zero]
  have hyc : dist y y.exists_maximal_ideal_of_valuation ≤ |y.mul_volume_ball_le_lintegral_of_circle_average| := by
    have h1 := Mri_100.dist_sq_eq_base_add_coord_sq hm y y.exists_maximal_ideal_of_valuation
    rw [Mri_100.valuation_projection_idem hm, Mri_100.filtration_invariant_eq_zero hm, dist_self, sub_zero] at h1
    have h2 : dist y y.exists_maximal_ideal_of_valuation ^ 2 ≤ |y.mul_volume_ball_le_lintegral_of_circle_average| ^ 2 := by rw [h1, sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 h2
  have h_loc_22616 : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ dist y (t • x) := by
    have := Mri_100.abs_sub_le_dist_of_normalized hm y (t • x)
    rwa [h_loc_19430, sub_zero] at this
  have := dist_triangle stable_under_fiber_extension y.exists_maximal_ideal_of_valuation (t • x)
  have := dist_triangle y.exists_maximal_ideal_of_valuation y (t • x)
  linarith [dist_comm y y.exists_maximal_ideal_of_valuation]

end ExtendedRiemannHypothesis_1.MatrixSeparation
