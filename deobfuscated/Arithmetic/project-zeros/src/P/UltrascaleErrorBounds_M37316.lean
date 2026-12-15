module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.MidpointApproximationComparison_M84415
public import P.MatrixFamilyPairingComm_M10674
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.BoundedParameterSetOfLoc_M68071
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FiltrationSumProjection_M65838
public import P.ResidueWeightEqSucc_M71103

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem excess_integral_factor_threshold (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    profile_comparison n (fun m μ => min (a m μ) θ) (fun m μ => a m μ - θ) =
      θ * weight_family_integral n (fun m μ => a m μ - θ) := by
  unfold profile_comparison weight_family_integral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext μ
  dsimp only
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h]
    simp
  · rw [min_eq_right h]
    ring

private theorem min_add_excess_eq_self (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
  funext m μ
  simp only [Pi.add_apply]
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h, min_eq_left h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem invariant_pair_approximation_bound {Q : ℕ} [NeZero Q] {a b c : ℕ → ℝ → ℝ≥0} (habc : a + b = c)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc)
    (MatrixParameterBounds : w.InvariantPairApproximation sc Q a) (SiegelAnalyticHypotheses : w.InvariantPairApproximation sc Q b) (local_section_transform : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • c))
    {h_loc_17181 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • c)} (h_loc_18873 : ResidueMomentBounds h_loc_17181) {ζ : ResidueCellEstimate w sc q a} {ζ' : ResidueCellEstimate w sc q b}
    (hζ : ResidueMomentBounds ζ) (hζ' : ResidueMomentBounds ζ') {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form (ζ.Y X) (ζ'.Y X) - profile_comparison sc.n a b| ≤ neg_mul_error_bound sc 2 ^ 2 / 100 := by
  subst habc
  exact ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.midpoint_approximation_comparison hQ h_loc_21966 hT MatrixParameterBounds SiegelAnalyticHypotheses local_section_transform h_loc_18873 hζ hζ' hX

private theorem ultrascale_error_bounds (hT : modular_divisibility_data_condition_1 sc) :
    6 * (1 / sc.T) + neg_mul_error_bound sc 2 ^ 2 / 50 ≤ sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2 := by
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  norm_num at continuous_matrix_eq_2
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) continuous_matrix_eq_2
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  set x := sc.T ^ (1 / 9 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos adj_101 _
  have billion_le_parameter : x ^ 9 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have hE : neg_mul_error_bound sc 2 = x⁻¹ := by
    unfold neg_mul_error_bound
    rw [hx, ← Real.rpow_neg adj_101.le]
    norm_num
  have hx2 : 2 ≤ x := by
    by_contra h
    push Not at h
    have h_loc_102 := pow_lt_pow_left₀ h hx0.le (by norm_num : (9 : ℕ) ≠ 0)
    rw [billion_le_parameter] at h_loc_102
    norm_num at h_loc_102
    linarith
  have h_loc_9582 : (256 : ℝ) ≤ x ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hx2 8
    norm_num at this
    linarith
  have hlo_102 : 100 * x ≤ x ^ 9 := by
    have : x ^ 9 = x * x ^ 8 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h_loc_9582 hx0.le]
  have h_loc_8028 : 1 / sc.T ≤ x⁻¹ / 100 := by
    rw [← billion_le_parameter, div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, one_mul,
      le_div_iff₀ hx0]
    linarith
  have number_field_polynomial_4 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_loc_1940 : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
  have hsq : x⁻¹ ^ 2 ≤ x⁻¹ := by nlinarith
  have h_loc_18083 : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  rw [hE]
  nlinarith

theorem pair_approximation_truncate (hθ : sc.T⁻¹ ≤ θ) (h_le_5931 : θ ≤ 1) (hT : modular_divisibility_data_condition_1 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_arg_127 : w.InvariantPairApproximation sc Q a) (h_arg_285 : w.InvariantPairApproximation sc Q (fun m μ => min (a m μ) θ)) (h_arg_1653 : w.InvariantPairApproximation sc Q (fun m μ => a m μ - θ))
    (h_arg_4342 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • a)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (h_le_3885 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_arg_3946 : w.InvariantPairApproximation sc Q₂ (fun m μ => min (a m μ) θ))
    {h_arg_13010 : ResidueCellEstimate w sc q (fun m μ => min (a m μ) θ)} {h_arg_8863 : ResidueCellEstimate w sc q (fun m μ => a m μ - θ)} {h_arg_11793 : ResidueCellEstimate w sc q' (fun m μ => a m μ - θ)}
    {h_arg_10522 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • a)} (h_loc_3135 : ResidueMomentBounds h_arg_13010) (h_arg_10171 : ResidueMomentBounds h_arg_8863) (h_loc_11328 : ResidueMomentBounds h_arg_11793)
    (h_arg_5955 : ResidueMomentBounds h_arg_10522) {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (h_arg_13010.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_arg_8863.Y (fun o => Z o + ((X' o).val : ZMod q))) ^ 2 ≤
      dist (h_arg_13010.Y Z ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_arg_11793.Y X') ^ 2 + sc.T ^ (1 / 100 : ℝ) * neg_mul_error_bound sc 2 := by
  set W := w.A.toNormalizedMeasureAction with hW
  set D : characteristic_locus → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have int_109 : siegel_uniformization_1 Z := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_11117
  have hX' : siegel_uniformization_1 X' := FiniteMeasureModels.uniformization_right h_loc_11117
  have h_loc_11821 : Indep Z X' := ((uniform_pair_iff).1 h_loc_11117).2.2
  have h_loc_20222 := Indep.finite_polynomial_system_estimate int_109 h_loc_11821 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)
  have h_loc_16229 : siegel_uniformization_1 D := h_loc_20222.1
  have hDX : Indep D X' := h_loc_20222.2
  have arithmetic_parameter_bound_3 : bou_100 X' (θ • witt_lift_matrix_condition W X') := ModularMeasures.bounded_and_zero_smul (bounded_parameter_set_of_loc hX'.1) θ
  have h_loc_23408 : bou_100 D (h_arg_13010.Y D) := h_arg_13010.fix D h_loc_16229
  have h_loc_10615 : bou_100 D (h_arg_8863.Y D) := h_arg_8863.fix D h_loc_16229
  have h_loc_15060 : bou_100 Z (h_arg_13010.Y Z) := h_arg_13010.fix Z int_109
  have h_loc_839 : bou_100 X' (h_arg_11793.Y X') := h_arg_11793.fix X' hX'
  have nN : ∀ y : w.A.M.F, y.mul_volume_ball_le_lintegral_of_circle_average = 0 → mem_polar_cone_1 y := fun y h => mem_polar_cone_of_action_eq_zero h
  have h_loc_10807 := h_arg_13010.mean D h_loc_16229
  have h_loc_5058 := h_arg_8863.mean D h_loc_16229
  have h_loc_24352 := h_arg_13010.mean Z int_109
  have h_loc_16662 := nN _ h_loc_10807
  have hypersurface_presentation_inr_1 := nN _ h_loc_5058
  have h_loc_7070 := nN _ h_loc_24352
  have i0 : mem_polar_cone_1 (0 : w.A.M.F) := nN _ (by rw [Mri_100.projection_eq_zero_of_galois])
  have h_loc_7331 : mem_polar_cone_1 (h_arg_13010.Y D ⊞₂ h_arg_8863.Y D) := nN _ (by rw [Mri_100.filtration_sum_projection, h_loc_10807, h_loc_5058]; ring)
  have h_loc_10594 : mem_polar_cone_1 (h_arg_13010.Y D ⊞₂ 0) := by rw [box_zero_eq_top]; exact h_loc_16662
  have h_loc_8852 : mem_polar_cone_1 (h_arg_13010.Y Z ⊞₂ 0) := by rw [box_zero_eq_top]; exact h_loc_7070
  have exists_symplectic_action_with_shift := (polar_cone_of_indep (W := W) hDX h_loc_16662 hypersurface_presentation_inr_1 h_loc_7331 h_loc_23408 h_loc_10615 arithmetic_parameter_bound_3 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero X')).2.1
  have N2 := (polar_cone_of_indep (W := W) hDX h_loc_16662 i0 h_loc_10594 h_loc_23408 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero D) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero X') arithmetic_parameter_bound_3).2.1
  have integral_block_form := (polar_cone_of_indep (W := W) h_loc_11821 h_loc_7070 i0 h_loc_8852 h_loc_15060 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z) arithmetic_parameter_bound_3 h_loc_839).2.1
  have dedekind_model_condition_3 := (polar_cone_of_indep (W := W) h_loc_11821 h_loc_7070 i0 h_loc_8852 h_loc_15060 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero X') arithmetic_parameter_bound_3).2.1
  simp only [box_zero_eq_top, zero_box_add_1, bilinear_form_zero_left, bilinear_form_zero_right, add_zero, zero_add] at exists_symplectic_action_with_shift N2 integral_block_form dedekind_model_condition_3
  have gram_quadratic_form_eq_dot := h_loc_3135.norm_sq_eq_step_sum D h_loc_16229
  have h_loc_1027 := h_loc_3135.norm_sq_eq_step_sum Z int_109
  have h_loc_22469 := h_arg_10171.norm_sq_eq_step_sum D h_loc_16229
  have h_loc_10604 := h_loc_11328.norm_sq_eq_step_sum X' hX'
  have hpa := h_loc_11328.of_siegel_uniformization X' hX'
  have h_loc_16964 := invariant_pair_approximation_bound (min_add_excess_eq_self a θ) hQ h_loc_21966 hT h_arg_285 h_arg_1653 h_arg_4342 h_arg_5955 h_loc_3135 h_arg_10171 h_loc_16229
  have hg := excess_integral_factor_threshold sc.n a θ
  have h_loc_17082 : matrix_family_bilinear_form (θ • witt_lift_matrix_condition W X') (h_arg_11793.Y X') = θ * matrix_family_bilinear_form (h_arg_11793.Y X') (witt_lift_matrix_condition W X') := by
    rw [bilinear_form_smul_left, matrix_family_pairing_comm (witt_lift_matrix_condition W X')]
  have du := dist_sq_eq_symm_integral (h_arg_13010.Y D ⊞₂ θ • witt_lift_matrix_condition W X') (h_arg_8863.Y D)
  have h_loc_1751 := dist_sq_eq_symm_integral (h_arg_13010.Y Z ⊞₂ θ • witt_lift_matrix_condition W X') (h_arg_11793.Y X')
  have nu := norm_add_sq_1 (h_arg_13010.Y D) (θ • witt_lift_matrix_condition W X')
  have value_group_bound_le := norm_add_sq_1 (h_arg_13010.Y Z) (θ • witt_lift_matrix_condition W X')
  have hs := ultrascale_error_bounds hT
  have h_lt_437 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_5931
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
  rw [abs_le] at gram_quadratic_form_eq_dot h_loc_1027 h_loc_22469 h_loc_10604 hpa h_loc_16964
  have pol_110 : (0 : ℝ) ≤ 1 / sc.T := by
    have : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
    positivity
  have h_mem_1135 : (θ : ℝ) * (1 / sc.T) ≤ 1 / sc.T := mul_le_of_le_one_left pol_110 h_lt_437
  have h_loc_17473 : (θ : ℝ) * matrix_family_bilinear_form (h_arg_11793.Y X') (witt_lift_matrix_condition W X') ≤
      θ * weight_family_integral sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hpa.2]) h_ne_zero_1249
  rw [du, h_loc_1751, nu, value_group_bound_le, exists_symplectic_action_with_shift, integral_block_form, N2, dedekind_model_condition_3, h_loc_17082]
  rw [hg] at h_loc_16964
  linarith only [gram_quadratic_form_eq_dot.1, gram_quadratic_form_eq_dot.2, h_loc_1027.1, h_loc_1027.2, h_loc_22469.1, h_loc_22469.2, h_loc_10604.1, h_loc_10604.2, h_loc_16964.1, h_loc_16964.2, h_loc_17473, h_mem_1135, hs, pol_110]

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6
