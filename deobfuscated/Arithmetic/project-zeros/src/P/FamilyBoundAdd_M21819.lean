module
public import P.ResidueDerivationData_M23050
public import P.MidpointApproximationComparison_M84415
public import P.DivScaleLeError_M64267
public import P.BoundedParameterSetAtZero_M54249
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures.ModularDistribution_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

theorem bounded_parameter_comparison_2 {Γ Δ : Type} {X : characteristic_locus → Γ} {V : characteristic_locus → Δ} (h_loc_2253 : Indep X V) {x x' y y' : w.A.M.F}
    (hx : bou_100 X x) (hx0 : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx' : bou_100 X x') (h_loc_24277 : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy : bou_100 V y) (hy' : bou_100 V y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have hF : joint_observable_condition (fun _ : Unit => X) := by
    refine ⟨fun _ => h_loc_2253.1, fun c => ?_⟩
    simp only [Finset.univ_unique, Finset.prod_singleton]
    congr 1
    funext ω
    exact propext ⟨fun h => h _, fun h u => by cases u; exact h⟩
  have hI : Indep (fun ω (_ : Unit) => X ω) V :=
    h_loc_2253.mono (fun ω ω' e => by simp [e]) (FiniteMeasureModels.random_variable_relation_refl V)
  obtain ⟨-, hd, -, -⟩ := independent_box_cone_estimate (W := w.A.toNormalizedMeasureAction) hF hI (fun _ => box_cone_of_observable w.A X)
    (fun _ z hz => ⟨mem_polar_cone_of_action_eq_zero hz.2, hz.1⟩) (x := fun _ => x) (x' := fun _ => x')
    (fun _ => ⟨hx, hx0⟩) (fun _ => ⟨hx', h_loc_24277⟩) hy hy'
  simpa [prime_power_fiber_scaling_finset_sum, ContinuousWeights.box_zero_eq_top] using hd

theorem nonnegative_family_bound_smul_5 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem family_bound_add_1 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) : nonnegative_function_family_bound n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, directional_valuation_bounds, az⟩ := ha
  obtain ⟨bounded_rename_monomial_mul_var, ⟨B, hB⟩, bounded_aeval_int, exists_common_pullback_ring⟩ := hb
  refine ⟨fun m => (am m).add (bounded_rename_monomial_mul_var m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (directional_valuation_bounds m μ) (bounded_aeval_int m μ), fun m hm => ?_⟩
  simp [az m hm, exists_common_pullback_ring m hm]

theorem ball_bound_smul_2 {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (h : transfer_invariant_valuation_predicate.is_ball_bound a) (t : ℝ≥0) : transfer_invariant_valuation_predicate.is_ball_bound (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem ball_bound_add_2 {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {a b : ℕ → ℝ → ℝ≥0} (ha : transfer_invariant_valuation_predicate.is_ball_bound a) (hb : transfer_invariant_valuation_predicate.is_ball_bound b) :
    transfer_invariant_valuation_predicate.is_ball_bound (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem profile_eq_mul_weight_of_constant {n : ℕ} {p b : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}
    (h : ∀ j μ, b j μ ≠ 0 → p j μ = lam) : profile_comparison n p b = lam * weight_family_integral n b := by
  unfold profile_comparison weight_family_integral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (p m μ : ℝ) * b m μ = lam * b m μ := by
    by_cases hb : b m μ = 0
    · simp [hb]
    · rw [h m μ hb]
  show (p m μ : ℝ) * (b m μ : ℝ) / μ = (lam : ℝ) * ((b m μ : ℝ) / μ)
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, mul_div_assoc]

theorem exists_large_scale_nat {q : ℕ} [NeZero q] (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc)
    (h_loc_2028 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_loc_17165 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have adj_101 : 0 < sc.T := by linarith
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_loc_1940 : 0 < Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_le_7173 : Real.exp (sc.T ^ (1 / 2000 : ℝ)) ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_right _ _
  have h_loc_19743 : (q : ℝ) * sc.T ^ 10 ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_left _ _
  have h_le_2254 : Real.log (max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ)))) ≤
      sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
    have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    rcases le_total ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with h | h
    · rw [max_eq_right h, Real.log_exp]; linarith
    · rw [max_eq_left h, Real.log_mul (ne_of_gt (by linarith)) (pow_pos adj_101 10).ne', Real.log_pow]
      push_cast; linarith
  generalize max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) = M at h_le_7173 h_loc_19743 h_le_2254
  have first_period_eq : 0 < M := lt_of_lt_of_le h_loc_1940 h_le_7173
  have h_loc_2104 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_le_1633 : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one first_period_eq.le
  have h_ne_zero_368 : 0 < (⌈M⌉₊ : ℝ) := lt_of_lt_of_le first_period_eq h_loc_2104
  refine ⟨⌈M⌉₊, by exact_mod_cast h_ne_zero_368, h_loc_19743.trans h_loc_2104, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (⌈M⌉₊ : ℝ) := Real.log_le_log h_loc_1940 (h_le_7173.trans h_loc_2104)
  · have number_field_polynomial_4 : 1 ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg adj_101.le _)
    have hM1 : 1 ≤ M := number_field_polynomial_4.trans h_le_7173
    have h_loc_5194 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) polynomial_relation_iff
    have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have h_ne_209 : (⌈M⌉₊ : ℝ) ≤ 2 * M := by linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log h_ne_zero_368 h_ne_209
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) first_period_eq.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T := by linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_2028

theorem residue_error_le_scaled_error (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    10 / sc.T + prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 / 25 ≤ sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h32 := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularDensity.div_scale_le_error hT
  have h12 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have he0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have he1 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ 1 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have hr : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have hlo_156 : 10 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 / 3 := by
    have : 10 / sc.T = (10 / 32) * (32 / sc.T) := by ring
    rw [this]
    nlinarith
  have hsq : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ^ 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by nlinarith
  nlinarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures.ModularDistribution_1

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem residue_derivation_moment_transfer (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {h_loc_22486 : ResidueCellEstimate w sc q p} {h_arg_4290 : ResidueCellEstimate w sc q ((1 - lam) • g')} {h_loc_1150 : ResidueCellEstimate w sc q' ((1 - lam) • g)}
    {h_arg_12674 : ResidueCellEstimate w sc q' ((1 - lam) • g')} {h_arg_10995 : ResidueCellEstimate w sc q ((1 - lam) • g)}
    (h_loc_16132 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_22486) (h_loc_2999 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_4290) (h_arg_6199 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_1150) (h_arg_2282 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_12674) (h_arg_464 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_10995)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist (h_loc_22486.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X') ^ 2 ≤
      dist (h_loc_22486.Y Z ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_arg_12674.Y X' ⊞₂ h_arg_10995.Y Z) ^ 2 + sc.T ^ (1 / 100 : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
  obtain ⟨h_loc_8499, h_loc_20584, h_loc_3364⟩ := uniform_pair_iff.1 h_loc_11117
  obtain ⟨h_mem_1021, hYX⟩ := Indep.finite_polynomial_system_estimate h_loc_8499 h_loc_3364 (fun x : ZMod q' => Equiv.subRight ((x.val : ℕ) : ZMod q))
  set Y : characteristic_locus → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with h_loc_21456
  have h_loc_22027 : siegel_uniformization_1 Y := h_mem_1021
  have h_loc_978 : Indep Y X' := hYX
  have h_loc_138 := ExtendedRiemannHypothesis_1.Inv_100.bounded_parameter_set_smul_matrix (w := w) lam X' h_loc_20584
  have h1 := ModularDistribution_1.bounded_parameter_comparison_2 h_loc_978 (h_loc_22486.fix _ h_loc_22027) (h_loc_22486.mean _ h_loc_22027) (h_arg_4290.fix _ h_loc_22027) (h_arg_4290.mean _ h_loc_22027)
    h_loc_138 (h_loc_1150.fix X' h_loc_20584)
  rw [ContinuousWeights.binary_sum_comm (h_arg_12674.Y X') (h_arg_10995.Y Z)]
  have h2 := ModularDistribution_1.bounded_parameter_comparison_2 h_loc_3364 (h_loc_22486.fix Z h_loc_8499) (h_loc_22486.mean Z h_loc_8499) (h_arg_10995.fix Z h_loc_8499) (h_arg_10995.mean Z h_loc_8499)
    h_loc_138 (h_arg_12674.fix X' h_loc_20584)
  rw [h1, h2]
  have e1 : dist (h_loc_22486.Y Y) (h_arg_4290.Y Y) ^ 2 = isi_100 (h_loc_22486.Y Y) ^ 2 + isi_100 (h_arg_4290.Y Y) ^ 2 - 2 * matrix_family_bilinear_form (h_loc_22486.Y Y) (h_arg_4290.Y Y) := by
    unfold matrix_family_bilinear_form; ring
  have e2 : dist (lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_loc_1150.Y X') ^ 2 = isi_100 (lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ^ 2 +
      isi_100 (h_loc_1150.Y X') ^ 2 - 2 * (lam * matrix_family_bilinear_form (h_loc_1150.Y X') (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')) := by
    rw [ContinuousWeights.matrix_family_pairing_comm (h_loc_1150.Y X'), ← ContinuousWeights.bilinear_form_smul_left]
    unfold matrix_family_bilinear_form; ring
  have spe_100 : dist (h_loc_22486.Y Z) (h_arg_10995.Y Z) ^ 2 = isi_100 (h_loc_22486.Y Z) ^ 2 + isi_100 (h_arg_10995.Y Z) ^ 2 - 2 * matrix_family_bilinear_form (h_loc_22486.Y Z) (h_arg_10995.Y Z) := by
    unfold matrix_family_bilinear_form; ring
  have finite_prime_condition_of_max_valuation_diff : dist (lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') (h_arg_12674.Y X') ^ 2 = isi_100 (lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ^ 2 +
      isi_100 (h_arg_12674.Y X') ^ 2 - 2 * (lam * matrix_family_bilinear_form (h_arg_12674.Y X') (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')) := by
    rw [ContinuousWeights.matrix_family_pairing_comm (h_arg_12674.Y X'), ← ContinuousWeights.bilinear_form_smul_left]
    unfold matrix_family_bilinear_form; ring
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]
  obtain ⟨commuting_matrix_polynomial_relation, hsg, h_surj_4, -⟩ := H.concatenate_intervals
  obtain ⟨htp, polynomial_growth_of_matrix_bounds, h_arg_1443, -⟩ := H.tiles
  have hc' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact le_trans le_add_self (H.le_top j μ)
  have hcc : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.standard_growth_le j μ) zero_le
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (H.le_top j μ)
  have hm' : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g')) j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num)) (H.le_top j μ)
  have hm : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) j μ ≤ top j μ := fun j μ => by
    have h0 := hcc j μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 ⊢
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num))
      (le_trans (add_le_add le_rfl h0) (H.le_top j μ))
  have h_loc_16852 := ModularDistribution_1.nonnegative_family_bound_smul_5 h_surj_4 (1 - lam)
  have integral_polynomial_condition_holds_3 := ModularDistribution_1.nonnegative_family_bound_smul_5 hsg (1 - lam)
  have h_loc_19146 := ModularDistribution_1.ball_bound_smul_2 h_arg_1443 (1 - lam)
  have transcendental_coordinate_one := ModularDistribution_1.ball_bound_smul_2 polynomial_growth_of_matrix_bounds (1 - lam)
  obtain ⟨Q, h_ne_zero_368, h_loc_1783, h_loc_8283, h_le_947⟩ := ModularDistribution_1.exists_large_scale_nat H.exists_small_power_specialization H.log_terms_le_fractional_powers H.augmented_variable
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  obtain ⟨LieBracketRetractConditions⟩ := (H.exists_uniform_prime_thresholds p commuting_matrix_polynomial_relation htp exists_ad_nilpotent_eigenvector_of_row_pairings).1 Q h_loc_8283 h_le_947
  obtain ⟨lift_period_matrix⟩ := (H.exists_uniform_prime_thresholds _ h_loc_16852 h_loc_19146 hc').1 Q h_loc_8283 h_le_947
  obtain ⟨CommutingMultiplicative⟩ := (H.exists_uniform_prime_thresholds _ integral_polynomial_condition_holds_3 transcendental_coordinate_one (fun j μ => (hcc j μ).trans (hc' j μ))).1 Q h_loc_8283 h_le_947
  have exists_bounded_lie_data_of_finite_index := ModularDistribution_1.nonnegative_family_bound_smul_5 (ModularDistribution_1.family_bound_add_1 commuting_matrix_polynomial_relation h_loc_16852) (1 / 2)
  have tm' := ModularDistribution_1.ball_bound_smul_2 (ModularDistribution_1.ball_bound_add_2 htp h_loc_19146) (1 / 2)
  have cont_diff_at_smul_fderiv_apply := ModularDistribution_1.nonnegative_family_bound_smul_5 (ModularDistribution_1.family_bound_add_1 commuting_matrix_polynomial_relation integral_polynomial_condition_holds_3) (1 / 2)
  have tm := ModularDistribution_1.ball_bound_smul_2 (ModularDistribution_1.ball_bound_add_2 htp transcendental_coordinate_one) (1 / 2)
  obtain ⟨h_arg_9437⟩ := (H.exists_uniform_prime_thresholds _ exists_bounded_lie_data_of_finite_index tm' hm').1 Q h_loc_8283 h_le_947
  obtain ⟨coordinate_relation_set⟩ := (H.exists_uniform_prime_thresholds _ cont_diff_at_smul_fderiv_apply tm hm).1 Q h_loc_8283 h_le_947
  obtain ⟨h_arg_11615, h_arg_1895⟩ := (H.exists_uniform_prime_thresholds _ exists_bounded_lie_data_of_finite_index tm' hm').2.1
  obtain ⟨h_arg_13010, h_loc_3135⟩ := (H.exists_uniform_prime_thresholds _ cont_diff_at_smul_fderiv_apply tm hm).2.1
  have h_le_3589 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_947
  have c1 := prime_power_residue_family_condition.midpoint_approximation_comparison h_loc_1783 h_le_3589 H.exists_small_power_specialization LieBracketRetractConditions lift_period_matrix h_arg_9437 h_arg_1895 h_loc_16132 h_loc_2999 h_loc_22027
  have c2 := prime_power_residue_family_condition.midpoint_approximation_comparison h_loc_1783 h_le_3589 H.exists_small_power_specialization LieBracketRetractConditions CommutingMultiplicative coordinate_relation_set h_loc_3135 h_loc_16132 h_arg_464 h_loc_8499
  have g1 : profile_comparison sc.n p ((1 - lam) • g') = lam * weight_family_integral sc.n ((1 - lam) • g') :=
    ModularDistribution_1.profile_eq_mul_weight_of_constant fun j μ h => H.inf_eq_map_ad_range j μ fun h0 => h (by simp [h0])
  have g2 : profile_comparison sc.n p ((1 - lam) • g) = lam * weight_family_integral sc.n ((1 - lam) • g) :=
    ModularDistribution_1.profile_eq_mul_weight_of_constant fun j μ h => H.inf_eq_map_ad_range j μ fun h0 => h (by
      have hg0 : g j μ = 0 := le_antisymm ((H.standard_growth_le j μ).trans h0.le) zero_le
      simp [hg0])
  rw [g1] at c1
  rw [g2] at c2
  have n1 := h_loc_16132.norm_sq_eq_step_sum _ h_loc_22027
  have power_growth_estimate_of_le_pow := h_loc_16132.norm_sq_eq_step_sum Z h_loc_8499
  have polynomial_bound_by_sixth_power := h_loc_2999.norm_sq_eq_step_sum _ h_loc_22027
  have eight_mul_sq_le_add_three_cube := h_arg_2282.norm_sq_eq_step_sum X' h_loc_20584
  have mixed_sum_le_cube := h_arg_6199.norm_sq_eq_step_sum X' h_loc_20584
  have triple_mul_le_cube := h_arg_464.norm_sq_eq_step_sum Z h_loc_8499
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) H.exists_small_power_specialization.1
  have hlo_200 : (0 : ℝ) ≤ lam := lam.2
  have level_ne_one : (lam : ℝ) ≤ 1 := by exact_mod_cast H.bounded_basis_of_large_gap
  have aev_102 : ∀ x y : ℝ, |x - y| ≤ 1 / sc.T → |(lam : ℝ) * x - lam * y| ≤ 1 / sc.T := by
    intro x y h
    rw [← mul_sub, abs_mul, abs_of_nonneg hlo_200]
    calc (lam : ℝ) * |x - y| ≤ 1 * (1 / sc.T) := mul_le_mul level_ne_one h (abs_nonneg _) zero_le_one
      _ = 1 / sc.T := one_mul _
  have p1 := aev_102 _ _ (h_arg_6199.of_siegel_uniformization X' h_loc_20584)
  have p2 := aev_102 _ _ (h_arg_2282.of_siegel_uniformization X' h_loc_20584)
  have hb := ModularDistribution_1.residue_error_le_scaled_error H.exists_small_power_specialization
  have hlo_156 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  rw [hlo_156] at hb
  rw [abs_le] at n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube mixed_sum_le_cube triple_mul_le_cube c1 c2 p1 p2
  linarith [n1.1, n1.2, power_growth_estimate_of_le_pow.1, power_growth_estimate_of_le_pow.2, polynomial_bound_by_sixth_power.1, polynomial_bound_by_sixth_power.2, eight_mul_sq_le_add_three_cube.1, eight_mul_sq_le_add_three_cube.2, mixed_sum_le_cube.1, mixed_sum_le_cube.2, triple_mul_le_cube.1, triple_mul_le_cube.2, c1.1, c1.2, c2.1, c2.2,
    p1.1, p1.2, p2.1, p2.2]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
