module
public import P.ResidueDerivationData_M23050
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

namespace ResidueClassMass

theorem family_bound_smul_of_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem ball_bound_smul_1 {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (ha : transfer_invariant_valuation_predicate.is_ball_bound a) (t : ℝ≥0) :
    transfer_invariant_valuation_predicate.is_ball_bound (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem one_le_log_scale_2 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem exists_large_auxiliary_modulus {T : ℝ} (hT : 100 ≤ T)
    (log_terms_le_fractional_powers : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_loc_17165 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have adj_101 : 0 < T := by linarith
  have hL := one_le_log_scale_2 hT
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have hle_130 : 0 ≤ lo := Real.rpow_nonneg adj_101.le _
  have number_field_polynomial_4 : 1 ≤ Real.exp lo := Real.one_le_exp hle_130
  have h_ne_zero_1243 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have hA1 : 1 ≤ Real.exp lo * T ^ 10 := one_le_mul_of_one_le_of_one_le number_field_polynomial_4 h_ne_zero_1243
  have hc1 : Real.exp lo * T ^ 10 ≤ (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Nat.le_ceil _
  have nor_101 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) < Real.exp lo * T ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_ne_zero_368 : (0 : ℝ) < (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp lo * T ^ 10⌉₊, by exact_mod_cast h_ne_zero_368, ?_, ?_, ?_⟩
  · have tan_101 : (0 : ℝ) < q := by exact_mod_cast hq
    have h_loc_5649 : (q : ℝ) ≤ Real.exp lo := by
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log tan_101).symm
        _ ≤ Real.exp lo := Real.exp_le_exp.mpr h_loc_17165
    exact (mul_le_mul_of_nonneg_right h_loc_5649 (by positivity)).trans hc1
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Real.exp lo * T ^ 10) :=
          Real.log_le_log (Real.exp_pos lo) (le_mul_of_one_le_right (Real.exp_pos lo).le h_ne_zero_1243)
      _ ≤ Real.log (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Real.log_le_log (by linarith) hc1
  · have h_loc_809 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h_loc_10225 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) ≤ Real.exp lo * T ^ 10 * Real.exp 1 := by nlinarith
    have h_le_7367 : Real.log (Real.exp lo * T   ^ 10 * Real.exp 1) = lo + 10 * Real.log T + 1 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_mul (Real.exp_pos lo).ne'     (by positivity), Real.log_exp, Real.log_pow]
      push_cast
      ring
    have := Real.log_le_log h_ne_zero_368 h_loc_10225
    linarith

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem profile_self_le_rpow (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Q : ℕ} [NeZero Q] {top a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ) :
    profile_comparison sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_le_6454 : 1 ≤ sc.Y := by linarith [sc.seven_le_scale]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.lower_scale_le_height⟩
  exact (profile_comparison_self_le_log ha h1 h_le_6454 hs).trans hT.2.1

theorem valuation_invariant_under_reflection {r : ℕ} (Z : characteristic_locus → ZMod r) :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => -1 - Z o) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z := by
  have hk : Setoid.ker (fun o => -1 - Z o) = Setoid.ker Z :=
    Setoid.ext fun a b => by
      show -1 - Z a = -1 - Z b ↔ Z a = Z b
      constructor
      · intro h
        have h' := congrArg (fun t => -1 - t) h
        simpa using h'
      · intro h
        rw [h]
  unfold witt_lift_matrix_condition
  rw [hk]

theorem scaled_error_le_sq_error (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    200 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 ∧ prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ 1 ∧
      20 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 ^ 2 := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 5000 ≤ Real.log sc.T := by
    have hlo_156 : (1 : ℝ) ≤ Real.log 10 := by
      have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 10 by linarith [Real.exp_one_lt_d9])
      rwa [Real.log_exp] at this
    calc (5000 : ℝ) ≤ 5000 * Real.log 10 := by nlinarith
      _ = Real.log ((10 : ℝ) ^ 5000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log sc.T := Real.log_le_log (by positivity) hT.1
  have e2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 = Real.exp (Real.log sc.T * (-(1 / 9))) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [Real.rpow_def_of_pos adj_101]
    norm_num
  have spe_100 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [Real.rpow_def_of_pos adj_101]
    norm_num
  have eval_sum_smul_basis : sc.T ^ (1 / 2000 : ℝ) = Real.exp (Real.log sc.T * (1 / 2000)) := Real.rpow_def_of_pos adj_101 _
  have eT : 200 / sc.T = 200 * Real.exp (-Real.log sc.T) := by
    rw [Real.exp_neg, Real.exp_log adj_101]
    ring
  rw [e2, spe_100, eval_sum_smul_basis, eT]
  refine ⟨?_, ?_, ?_⟩
  · have h : (200 : ℝ) ≤ Real.exp (Real.log sc.T * (8 / 9)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (8 / 9))
      nlinarith
    calc 200 * Real.exp (-Real.log sc.T) ≤ Real.exp (Real.log sc.T * (8 / 9)) * Real.exp (-Real.log sc.T) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = Real.exp (Real.log sc.T * (-(1 / 9))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have h : (20 : ℝ) ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (1 / 27 - 1 / 2000))
      nlinarith
    calc 20 * Real.exp (Real.log sc.T * (-(1 / 9))) * Real.exp (Real.log sc.T * (1 / 2000))
        ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) * Real.exp (Real.log sc.T * (-(1 / 9))) *
            Real.exp (Real.log sc.T * (1 / 2000)) := by gcongr
      _ = Real.exp (Real.log sc.T * (-(1 / 27))) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
          congr 1
          ring

end ResidueClassMass

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace ResidueClassMass

theorem scaled_complement_le_top (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)

theorem smul_profile_le_top (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
  refine le_trans ?_ (scaled_complement_le_top H j μ)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (H.standard_growth_le j μ) (by positivity)

theorem exists_uniform_independent_remainder {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    siegel_uniformization_1 (fun o => Z o - ((X' o).val : ZMod q)) ∧ siegel_uniformization_1 X' ∧
      Indep (fun o => Z o - ((X' o).val : ZMod q)) X' := by
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hU : siegel_uniformization_1 fun o => (Z o - ((X' o).val : ZMod q), X' o) :=
    uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv e) (fun o => (Z o, X' o)) h_loc_11117
  exact ⟨siegel_uniformization_1.exists_level_three_translate (E' := X') hU, siegel_uniformization_1.snd (E := fun o => Z o - ((X' o).val : ZMod q)) hU, siegel_uniformization_1.alg_100 hU⟩

theorem pairing_of_indep_uniform {r r' : ℕ} [NeZero r] [NeZero r'] {a b : ℕ → ℝ → ℝ≥0}
    (ζ : ResidueCellEstimate w sc r a) (ζ' : ResidueCellEstimate w sc r' b) {U : characteristic_locus → ZMod r} {V : characteristic_locus → ZMod r'}
    (hU : siegel_uniformization_1 U) (hV : siegel_uniformization_1 V) (hI : Indep U V) : matrix_family_bilinear_form (ζ.Y U) (ζ'.Y V) = 0 :=
  ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6.bilinear_form_eq_zero_of_indep_1 hI (mem_polar_cone_of_action_eq_zero (ζ.mean U hU)) (ζ.fix U hU) (ζ'.fix V hV)

theorem residue_cell_comparison_2 {h_arg_4290 : ResidueCellEstimate w sc q ((1 - lam) • g')} {h_loc_1150 : ResidueCellEstimate w sc q' ((1 - lam) • g)}
    (h_loc_2999 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_4290) (h_arg_6199 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_1150)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X')
        ((2 : ℝ≥0) • h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 ≤
      profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') + profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) +
        2 / sc.T := by
  obtain ⟨hY, hX', hI⟩ := exists_uniform_independent_remainder h_loc_11117
  have h0 := pairing_of_indep_uniform h_arg_4290 h_loc_1150 hY hX' hI
  have exists_bezout_on_zero_locus := (abs_le.mp (h_loc_2999.norm_sq_eq_step_sum _ hY)).2
  have arithmetic_lie_lift := (abs_le.mp (h_arg_6199.norm_sq_eq_step_sum _ hX')).2
  have key : dist (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X')
      ((2 : ℝ≥0) • h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 =
      isi_100 (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + isi_100 (h_loc_1150.Y X') ^ 2 := by
    rw [dist_sq_eq_symm_integral, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ (h_arg_4290.Y _), ContinuousWeights.pairing_add_self, h0]
    push_cast
    ring
  have definable_formula_exists_arrays : 2 / sc.T = 2 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem derived_residue_moment_bound (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {h_arg_4290 : ResidueCellEstimate w sc q ((1 - lam) • g')} {h_loc_1150 : ResidueCellEstimate w sc q' ((1 - lam) • g)}
    {h_arg_10995 : ResidueCellEstimate w sc q ((1 - lam) • g)} (h_loc_2999 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_4290) (h_arg_6199 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_1150) (h_arg_464 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_10995)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X') ((2 : ℝ≥0) • h_arg_10995.Y Z) ^ 2 ≤
      profile_comparison sc.n ((1 - lam) • g') ((1 - lam) • g') + profile_comparison sc.n ((1 - lam) • g) ((1 - lam) • g) +
        6 / sc.T + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
  obtain ⟨hY, hX', hI⟩ := exists_uniform_independent_remainder h_loc_11117
  have int_109 : siegel_uniformization_1 Z := siegel_uniformization_1.exists_level_three_translate (E' := X') h_loc_11117
  have h0 := pairing_of_indep_uniform h_arg_4290 h_loc_1150 hY hX' hI
  have exists_bezout_on_zero_locus := (abs_le.mp (h_loc_2999.norm_sq_eq_step_sum _ hY)).2
  have arithmetic_lie_lift := (abs_le.mp (h_arg_6199.norm_sq_eq_step_sum _ hX')).2
  have ny := (abs_le.mp (h_arg_464.norm_sq_eq_step_sum _ int_109)).2
  have hK := residue_moment_estimate_3 H h_loc_2999 h_arg_6199 (family_bound_smul_of_le H.concatenate_intervals.2.1 _) (ball_bound_smul_1 H.tiles.2.1 _)
    (smul_profile_le_top H) h_arg_464 h_loc_11117
  have key : dist (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X') ((2 : ℝ≥0) • h_arg_10995.Y Z) ^ 2 =
      isi_100 (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + isi_100 (h_loc_1150.Y X') ^ 2 + 4 * isi_100 (h_arg_10995.Y Z) ^ 2 -
        4 * matrix_family_bilinear_form (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X') (h_arg_10995.Y Z) := by
    rw [dist_sq_eq_symm_integral, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, h0]
    push_cast
    ring
  have definable_determinant_product_equations : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem derived_pair_approximation_bound (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam) {Q : ℕ} [NeZero Q]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.InvariantPairApproximation sc Q ((1 - lam) • g'))
    {h_arg_4290 : ResidueCellEstimate w sc q ((1 - lam) • g')} {h_arg_12674 : ResidueCellEstimate w sc q' ((1 - lam) • g')}
    (h_loc_2999 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_4290) (h_arg_2282 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_12674)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (mat_100 w.A.toNormalizedMeasureAction 1 (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')) (h_arg_12674.Y X') ≤
      prime_power_residue_family_condition.neg_mul_error_bound sc 2 + (2 / sc.T + 100 * sc.e) := by
  classical
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have hq4 : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity)).trans H.qq
  set P : characteristic_locus → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := h_loc_11117.1
  obtain ⟨hY, hX', -⟩ := exists_uniform_independent_remainder h_loc_11117
  have hI : Indep Z X' := siegel_uniformization_1.alg_100 h_loc_11117
  have h_loc_20222 : ∀ V : characteristic_locus → ZMod q × ZMod q', siegel_uniformization_1 V →
      siegel_uniformization_1 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (exists_uniform_independent_remainder (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  let y : Inv_100 w (ZMod q × ZMod q') := h_arg_4290.toInv_100.exi_108 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) h_loc_20222
  let y' : Inv_100 w (ZMod q × ZMod q') := FiniteIndexData.exi_108 Prod.snd FiniteIndexData.snd_projection_condition h_arg_12674.toInv_100
  have hu : admissible_parameter ((square_corner_bounds_map 1 Prod.snd (square_corner_bounds_map 1 Prod.fst y)).Y P) :=
    bou_100.parameter_condition_of_local ((square_corner_bounds_map 1 Prod.snd (square_corner_bounds_map 1 Prod.fst y)).fix P h_loc_11117) hloc
  have hu' : admissible_parameter ((square_corner_bounds_map 1 Prod.snd (square_corner_bounds_map 1 Prod.fst y')).Y P) :=
    bou_100.parameter_condition_of_local ((square_corner_bounds_map 1 Prod.snd (square_corner_bounds_map 1 Prod.fst y')).fix P h_loc_11117) hloc
  have hsplit := independent_factor_estimate (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P h_loc_11117 hI (x := 0) (x' := h_arg_12674.Y X')
    (bounded_parameter_set_zero_2 _) (h_arg_12674.fix X' hX') projection_zero (h_arg_12674.mean X' hX') (by rw [Ari_102.MetricCone.zero_box_add_1]; rfl)
  have hR : mat_100 w.A.toNormalizedMeasureAction 1 (h_arg_12674.Y X' ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') = h_arg_12674.Y X' := hsplit
  rw [← hR]
  have hneg := residue_moment_estimate_2 H.exists_small_power_specialization hQ h_loc_21966 J h_loc_2999 hY
  let e0 : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (-1 - v.1, v.2)
      invFun := fun v => (-1 - v.1, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have h_diff : siegel_uniformization_1 fun o => (-1 - Z o, X' o) := uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv e0) P h_loc_11117
  have hc := prime_power_residue_family_condition.residue_cell_estimate_comparison hq4 hQ h_loc_21966 H.exists_small_power_specialization J h_loc_2999 h_arg_2282 h_diff
  rw [valuation_invariant_under_reflection] at hc
  have h_loc_24996 : (fun o => (-1 - Z o) + ((X' o).val : ZMod q)) =
      fun o => -1 - (Z o - ((X' o).val : ZMod q)) := by
    funext o
    ring
  rw [h_loc_24996] at hc
  calc _ ≤ dist (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂
          (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')
        (h_arg_12674.Y X' ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') :=
        dist_local_mean_le hu hu' 1
    _ ≤ dist (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
        (h_arg_12674.Y X' ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := ModularMeasures.dist_add_right_le _ _ _
    _ ≤ dist (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
          (h_arg_4290.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) +
        dist (h_arg_4290.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)
          (h_arg_12674.Y X' ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := dist_triangle _ _ _
    _ ≤ (2 / sc.T + 100 * sc.e) + prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
        refine add_le_add ?_ ?_
        · rw [dist_comm]
          exact (ModularMeasures.dist_add_right_le _ _ _).trans hneg
        · simpa only [one_smul] using hc
    _ = prime_power_residue_family_condition.neg_mul_error_bound sc 2 + (2 / sc.T + 100 * sc.e) := by ring

end ResidueClassMass

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
