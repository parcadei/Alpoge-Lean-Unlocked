module
public import P.ResidueDerivationData_M23050
public import P.FamilyBoundSmulOfLe_M25562
public import P.LogBoundsOfExpWindow_M67556
public import P.CastValNegOneSub_M75056
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.IndependentFactorEstimate_M13521
public import P.ResidueCellEstimateComparison_M73642
public import P.BilinearFormEqZeroOfIndep_M62066
public import P.MatrixFamilyPairingComm_M10674
public import P.ExistsSeqLiftWithAlgebraicExtension_M03765
public import P.BinarySumComm_M19347
public import P.BoundedMultiplierOfCellBounds_M26407
public import P.DisjointAverageNormDistBounds_M28661
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SevenLeScale_M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

set_option maxHeartbeats 800000 in
theorem residue_derivation_transfer (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {h_arg_4290 : ResidueCellEstimate w sc q ((1 - lam) • g')} {h_loc_1150 : ResidueCellEstimate w sc q' ((1 - lam) • g)}
    {h_arg_12674 : ResidueCellEstimate w sc q' ((1 - lam) • g')} {h_arg_10995 : ResidueCellEstimate w sc q ((1 - lam) • g)}
    (h_loc_2999 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_4290) (h_arg_6199 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_1150) (h_arg_2282 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_12674) (h_arg_464 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_10995)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (mat_100 w.A.toNormalizedMeasureAction 2 (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X' ⊞₂
        (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X'))
      (h_arg_12674.Y X' ⊞₂ h_arg_10995.Y Z) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  classical
  have hT := H.exists_small_power_specialization
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  obtain ⟨double_block_equiv_1, h_le_1398, specialize_rename_eq_aeval⟩ := ResidueClassMass.scaled_error_le_sq_error hT
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.exists_level_three_translate (E' := X') h_loc_11117
  have hX' : siegel_uniformization_1 X' := siegel_uniformization_1.snd (E := Z) h_loc_11117
  have hI : Indep Z X' := siegel_uniformization_1.alg_100 h_loc_11117
  obtain ⟨Q, h_ne_zero_368, h_loc_1783, h_loc_8283, h_le_947⟩ :=
    ResidueClassMass.exists_large_auxiliary_modulus h_loc_22210 H.log_terms_le_fractional_powers (Nat.pos_of_ne_zero (NeZero.ne q)) H.augmented_variable
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  have h_loc_12365 : w.InvariantPairApproximation sc Q ((1 - lam) • g') :=
    ((H.exists_uniform_prime_thresholds _ (ResidueClassMass.family_bound_smul_of_le H.concatenate_intervals.2.2.1 _) (ResidueClassMass.ball_bound_smul_1 H.tiles.2.2.1 _)
      (ResidueClassMass.scaled_complement_le_top H)).1 Q h_loc_8283 h_le_947).some
  have h_loc_2214 : w.InvariantPairApproximation sc Q top := ((H.exists_uniform_prime_thresholds top H.concatenate_intervals.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q h_loc_8283 h_le_947).some
  have hA := ResidueClassMass.profile_self_le_rpow hT h_loc_2214 (ResidueClassMass.family_bound_smul_of_le H.concatenate_intervals.2.2.1 (1 - lam)).1
    (ResidueClassMass.scaled_complement_le_top H)
  have hB := ResidueClassMass.profile_self_le_rpow hT h_loc_2214 (ResidueClassMass.family_bound_smul_of_le H.concatenate_intervals.2.1 (1 - lam)).1
    (ResidueClassMass.smul_profile_le_top H)
  have h_loc_20222 : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V →
      siegel_uniformization_1 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (ResidueClassMass.exists_uniform_independent_remainder (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  have hfst : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V → siegel_uniformization_1 fun o => (V o).1 :=
    fun V hV => siegel_uniformization_1.exists_level_three_translate (E' := fun o => (V o).2) hV
  have hsnd : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V → siegel_uniformization_1 fun o => (V o).2 :=
    fun V hV => siegel_uniformization_1.snd (E := fun o => (V o).1) hV
  let shi_101 : Inv_100 w (ZMod q × ZMod q') :=
    h_arg_4290.toInv_100.exi_108 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) h_loc_20222
  let analytic_relation_fraction : Inv_100 w (ZMod q × ZMod q') := add shi_101 (h_loc_1150.toInv_100.exi_108 Prod.snd hsnd)
  let h_loc_3066 : Inv_100 w (ZMod q × ZMod q') := (h_arg_10995.toInv_100.exi_108 Prod.fst hfst).smul 2
  let self_adjoint_lie_projection_sum : Inv_100 w (ZMod q × ZMod q') := shi_101.smul 2
  have hN1 : SquareCornerBounds analytic_relation_fraction self_adjoint_lie_projection_sum (Real.sqrt (profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') +
      profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (ResidueClassMass.residue_cell_comparison_2 h_loc_2999 h_arg_6199 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have hN2 : SquareCornerBounds analytic_relation_fraction h_loc_3066 (Real.sqrt (profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') +
      profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (ResidueClassMass.derived_residue_moment_bound H h_loc_2999 h_arg_6199 h_arg_464 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have s1 := SquareCornerBounds.exists_annihilator_mod_principal 2 Prod.fst Prod.snd hN1 (exi_114 Z X') h_loc_11117
  have s2 := SquareCornerBounds.exists_annihilator_mod_principal 2 Prod.fst Prod.snd hN2 (exi_114 Z X') h_loc_11117
  have upper_half_plane_twist : (exists_annihilator_mod_principal 2 Prod.fst Prod.snd analytic_relation_fraction).Y (exi_114 Z X') =
      mat_100 w.A.toNormalizedMeasureAction 2 (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X' ⊞₂
        (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') := rfl
  have split_variable_equiv : (exists_annihilator_mod_principal 2 Prod.fst Prod.snd h_loc_3066).Y (exi_114 Z X') = (2 : ℝ≥0) • h_arg_10995.Y Z :=
    (independent_factor_estimate (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) h_loc_3066 (exi_114 Z X')
      h_loc_11117 hI (x := (2 : ℝ≥0) • h_arg_10995.Y Z) (x' := 0) (ModularMeasure_3.bounded_and_zero_smul (h_arg_10995.fix Z int_109) 2) (bounded_parameter_set_zero_2 _)
      (by rw [Mri_100.residue_weight_eq_succ, h_arg_10995.mean Z int_109, mul_zero]) projection_zero (by rw [Ari_102.MetricCone.box_zero_eq_top]; rfl)).trans rfl
  have logarithmic_error_bound_1 : (exists_annihilator_mod_principal 2 Prod.fst Prod.snd self_adjoint_lie_projection_sum).Y (exi_114 Z X') =
      (2 : ℝ≥0) • (exists_annihilator_mod_principal 1 Prod.fst Prod.snd shi_101).Y (exi_114 Z X') := by
    have h := annihilator_smul_apply (w := w) 1 2 (by norm_num) Prod.fst Prod.snd shi_101 (exi_114 Z X') h_loc_11117
    rwa [mul_one] at h
  have eA : (exists_annihilator_mod_principal 1 Prod.fst Prod.snd shi_101).Y (exi_114 Z X') =
      mat_100 w.A.toNormalizedMeasureAction 1 (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') := rfl
  have h3 := ResidueClassMass.derived_pair_approximation_bound H h_loc_1783 h_le_947 h_loc_12365 h_loc_2999 h_arg_2282 h_loc_11117
  rw [← eA] at h3
  rw [← upper_half_plane_twist]
  have mem_succ_of_bounded_iteration := abs_le.mp (h_arg_2282.norm_sq_eq_step_sum X' hX')
  have ny := abs_le.mp (h_arg_464.norm_sq_eq_step_sum Z int_109)
  have hx2 := sq_nonneg (isi_100 (h_arg_12674.Y X'))
  have hy2 := sq_nonneg (isi_100 (h_arg_10995.Y Z))
  have h_le_4421 : 0 ≤ 1 / sc.T := by positivity
  have h_le_6561 : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith
  have definable_formula_exists_arrays : 2 / sc.T = 2 * (1 / sc.T) := by ring
  have definable_determinant_product_equations : 6 / sc.T = 6 * (1 / sc.T) := by ring
  have definable_exists_det_product : 8 / sc.T = 8 * (1 / sc.T) := by ring
  have h_loc_7609 : 200 / sc.T = 200 * (1 / sc.T) := by ring
  have hS0 : 0 ≤ profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') +
      profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T := by linarith [mem_succ_of_bounded_iteration.2, ny.2]
  have he0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := Real.rpow_nonneg adj_101.le _
  have h_loc_6700 : 0 ≤ profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') +
      profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by linarith
  have d1 : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd analytic_relation_fraction).Y (exi_114 Z X')) ((2 : ℝ≥0) • h_arg_12674.Y X') ≤
      Real.sqrt (profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') +
        profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) +
        2 * (prime_power_residue_family_condition.neg_mul_error_bound sc 2 + (2 / sc.T + 100 * sc.e)) := by
    have hs : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd self_adjoint_lie_projection_sum).Y (exi_114 Z X')) ((2 : ℝ≥0) • h_arg_12674.Y X') ≤
        2 * (prime_power_residue_family_condition.neg_mul_error_bound sc 2 + (2 / sc.T + 100 * sc.e)) := by
      rw [logarithmic_error_bound_1, MetricCone.dist_smul_smul_1]
      push_cast
      linarith [h3]
    linarith [dist_triangle ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd analytic_relation_fraction).Y (exi_114 Z X'))
      ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd self_adjoint_lie_projection_sum).Y (exi_114 Z X')) ((2 : ℝ≥0) • h_arg_12674.Y X'), s1]
  have d2 : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd analytic_relation_fraction).Y (exi_114 Z X')) ((2 : ℝ≥0) • h_arg_10995.Y Z) ≤
      Real.sqrt (profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') +
        profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
    rw [← split_variable_equiv]
    exact s2
  have hxy : matrix_family_bilinear_form (h_arg_12674.Y X') (h_arg_10995.Y Z) = 0 := by
    rw [matrix_family_pairing_comm]
    exact ResidueClassMass.pairing_of_indep_uniform h_arg_10995 h_arg_12674 int_109 hX' hI
  have d3 : 4 * (profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') +
      profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g)) - 8 / sc.T ≤
      dist ((2 : ℝ≥0) • h_arg_12674.Y X') ((2 : ℝ≥0) • h_arg_10995.Y Z) ^ 2 := by
    rw [MetricCone.dist_smul_smul_1, mul_pow, dist_sq_eq_symm_integral, hxy]
    push_cast
    linarith [mem_succ_of_bounded_iteration.1, ny.1]
  have hmid : h_arg_12674.Y X' ⊞₂ h_arg_10995.Y Z = Had_100.mid ((2 : ℝ≥0) • h_arg_12674.Y X') ((2 : ℝ≥0) • h_arg_10995.Y Z) := by
    rw [midpoint_eq_half_smul_sum, ← smul_metric_cone_box, smul_smul]
    norm_num
  have uniform_point_valuation_bound := Had_100.dist_midpoint_sq_le ((2 : ℝ≥0) • h_arg_12674.Y X') ((2 : ℝ≥0) • h_arg_10995.Y Z)
    ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd analytic_relation_fraction).Y (exi_114 Z X'))
  rw [← hmid] at uniform_point_valuation_bound
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hss : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have hr0 : 0 ≤ Real.sqrt (profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') +
      profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) := Real.sqrt_nonneg _
  have h_loc_5812 := Real.sq_sqrt hS0
  have h_le_4321 := Real.sq_sqrt h_loc_6700
  have rea_104 : Real.sqrt (profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') +
      profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
    by_contra hc
    push_neg at hc
    have h4 := mul_self_lt_mul_self (by positivity) hc
    have h5 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le hs1 hs1
    have h_loc_8733 : 2 / sc.T = 2 * (1 / sc.T) := by ring
    nlinarith
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have has_matrix_derivative_at_ratio : 0 ≤ dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd analytic_relation_fraction).Y (exi_114 Z X')) ((2 : ℝ≥0) • h_arg_12674.Y X') := dist_nonneg
  have h_loc_8823 : 0 ≤ dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd analytic_relation_fraction).Y (exi_114 Z X')) ((2 : ℝ≥0) • h_arg_10995.Y Z) := dist_nonneg
  have D1 := mul_self_le_mul_self has_matrix_derivative_at_ratio d1
  have D2 := mul_self_le_mul_self h_loc_8823 d2
  have prime_bound_le : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 + (2 / sc.T + 100 * sc.e) := by
    linarith [dist_nonneg (x := (exists_annihilator_mod_principal 1 Prod.fst Prod.snd shi_101).Y (exi_114 Z X')) (y := h_arg_12674.Y X')]
  have hδ2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 + (2 / sc.T + 100 * sc.e) ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by linarith
  have shifted_commutator_sandwich_eq_zero := mul_le_mul hδ2 rea_104 hr0 (by positivity)
  have mul_106 := mul_le_mul hδ2 hδ2 prime_bound_le (by positivity)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : prime_power_residue_family_condition.neg_mul_error_bound sc 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_left (h_le_1398.trans hs1) he0
  have scaled_product_le_scaled_sq : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 * sc.T ^ (1 / 2000 : ℝ) := le_mul_of_one_le_right he0 hs1
  have hD : dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd analytic_relation_fraction).Y (exi_114 Z X')) (h_arg_12674.Y X' ⊞₂ h_arg_10995.Y Z) ^ 2 ≤
      prime_power_residue_family_condition.neg_mul_error_bound sc 3 ^ 2 := by
    linarith
  have h_le_6153 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := Real.rpow_nonneg adj_101.le _
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self h_le_6153 hc
  nlinarith [hD]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
