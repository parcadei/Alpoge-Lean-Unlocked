module
public import P.ResidueDerivationData_M23050
public import P.InvariantPairApproximationTransfer_M74242
public import P.InvariantPairMidpointEstimate_M69813
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace GaloisResidues

theorem nonnegative_family_bound_add_3 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (hb : com_125.nonnegative_function_family_bound n b) :
    com_125.nonnegative_function_family_bound n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, h_arg_11293, hz'⟩ := hb
  refine ⟨fun j => (hm j).add (hm' j), ⟨B + B', fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hB j μ) (hB' j μ)
  · simp only [Pi.add_apply]; exact add_le_add (hanti j μ) (h_arg_11293 j μ)
  · funext μ; simp [hz j hj, hz' j hj]

theorem family_bound_smul_of_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem ball_bound_add {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {a b : ℕ → ℝ → ℝ≥0} (ha : transfer_invariant_valuation_predicate.is_ball_bound a) (hb : transfer_invariant_valuation_predicate.is_ball_bound b) :
    transfer_invariant_valuation_predicate.is_ball_bound (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem ball_bound_smul_1 {transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset} {a : ℕ → ℝ → ℝ≥0} (ha : transfer_invariant_valuation_predicate.is_ball_bound a) (t : ℝ≥0) :
    transfer_invariant_valuation_predicate.is_ball_bound (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem half_add_le_of_le {a b top : ℕ → ℝ → ℝ≥0} (ha : ∀ j μ, a j μ ≤ top j μ) (hb : ∀ j μ, b j μ ≤ top j μ) :
    ∀ j μ, ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ top j μ := by
  intro j μ
  have h := add_le_add (ha j μ) (hb j μ)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (top j μ + top j μ) := by gcongr
    _ = top j μ := by rw [← two_mul, ← mul_assoc]; norm_num

theorem weight_sequence_bounds (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := le_trans (show (2 : ℝ) ≤ 10 by norm_num) (hlo_156.trans H.exists_small_power_specialization.1)
  have adj_101 : 0 < sc.T := by linarith
  set M : ℝ := max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with hM
  have hM1 : 1 ≤ M := le_trans (Real.one_le_exp (by positivity)) (le_max_right _ _)
  have hcM : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast hpos, le_trans (le_max_left _ _) hcM, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hcM)
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith); linarith
    have tan_101 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have h_le_2254 : Real.log M ≤ sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
      rcases max_cases ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hM, h, Real.log_mul tan_101 (pow_pos adj_101 10).ne', Real.log_pow]; push_cast; linarith [H.augmented_variable]
      · rw [hM, h, Real.log_exp]; linarith
    have h_loc_5194 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) polynomial_relation_iff
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log hpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.log_terms_le_fractional_powers]

end GaloisResidues

open GaloisResidues

theorem residue_cell_comparison_1 (H : ResidueDerivationData w sc transfer_invariant_valuation_predicate q q' p g g' top lam)
    {ζ₁ : ResidueCellEstimate w sc q (p + (1 - lam) • g')} {ζ₂ : ResidueCellEstimate w sc q' g} {h_loc_22486 : ResidueCellEstimate w sc q p}
    {h_arg_4290 : ResidueCellEstimate w sc q ((1 - lam) • g')} {h_loc_1150 : ResidueCellEstimate w sc q' ((1 - lam) • g)}
    (hζ₁ : prime_power_residue_family_condition.ResidueMomentBounds ζ₁) (hζ₂ : prime_power_residue_family_condition.ResidueMomentBounds ζ₂) (h_loc_16132 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_22486) (h_loc_2999 : prime_power_residue_family_condition.ResidueMomentBounds h_arg_4290) (h_arg_6199 : prime_power_residue_family_condition.ResidueMomentBounds h_loc_1150)
    {Z : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} (h_loc_11117 : siegel_uniformization_1 fun o => (Z o, X' o)) :
    dist ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X')
      ((h_loc_22486.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X') ⊞₂ (h_arg_4290.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_loc_1150.Y X')) ≤
      3 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
  classical
  have int_109 : siegel_uniformization_1 Z := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_11117
  have hX' : siegel_uniformization_1 X' := FiniteMeasureModels.uniformization_right h_loc_11117
  have h_loc_11821 : Indep Z X' := ((uniform_pair_iff).1 h_loc_11117).2.2
  obtain ⟨h_loc_304, hYX⟩ := Indep.finite_polynomial_system_estimate int_109 h_loc_11821 (fun x : ZMod q' => Equiv.subRight (((x.val : ℕ)) : ZMod q))
  change siegel_uniformization_1 (fun o => Z o - ((X' o).val : ZMod q)) at h_loc_304
  change Indep (fun o => Z o - ((X' o).val : ZMod q)) X' at hYX
  set Y : characteristic_locus → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hY
  set W := w.A.toNormalizedMeasureAction with hW
  have hc1 : (1 - lam) ≤ 1 := tsub_le_self
  obtain ⟨Q, h_ne_zero_368, h_loc_1783, h_loc_8283, h_le_947⟩ := weight_sequence_bounds H
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  have hlo_156 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (show (1 : ℝ) ≤ 10 by norm_num) (hlo_156.trans H.exists_small_power_specialization.1)
  have h_loc_20828 : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    H.qq.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg q) (one_le_pow₀ pol_110)) h_loc_1783)
  obtain ⟨sp, sg, h_loc_10991, -⟩ := H.concatenate_intervals
  obtain ⟨sum_vanishes_iff_on_uniqueness_sets, tg, tg', -⟩ := H.tiles
  have hu : ∀ j μ, (p + (1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using H.le_top j μ
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_right (by positivity)) (hu j μ)
  have hf : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_left (by positivity)) (hu j μ)
  have h_le_4396 : ∀ j μ, g' j μ ≤ top j μ := fun j μ => by
    rcases H.zero_or_one j μ with h0 | h1
    · rw [h0]; positivity
    · have h := H.le_top j μ
      rw [H.inf_eq_map_ad_range j μ (by rw [h1]; exact one_ne_zero), h1, mul_one, add_tsub_cancel_of_le H.bounded_basis_of_large_gap] at h
      rw [h1]; exact h
  have hgtop : ∀ j μ, g j μ ≤ top j μ := fun j μ => (H.standard_growth_le j μ).trans (h_le_4396 j μ)
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) hc1) (hgtop j μ)
  have sup : ∀ a : ℕ → ℝ → ℝ≥0, com_125.nonnegative_function_family_bound sc.n a → transfer_invariant_valuation_predicate.is_ball_bound a → (∀ j μ, a j μ ≤ top j μ) →
      Nonempty (w.InvariantPairApproximation sc Q a) ∧ (∃ ζ : ResidueCellEstimate w sc q a, prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧ (∃ ζ : ResidueCellEstimate w sc q' a, prime_power_residue_family_condition.ResidueMomentBounds ζ) :=
    fun a uniform_bound_self_adjoint_integral_matrix ta ha => ⟨(H.exists_uniform_prime_thresholds a uniform_bound_self_adjoint_integral_matrix ta ha).1 Q h_loc_8283 h_le_947, (H.exists_uniform_prime_thresholds a uniform_bound_self_adjoint_integral_matrix ta ha).2.1, (H.exists_uniform_prime_thresholds a uniform_bound_self_adjoint_integral_matrix ta ha).2.2⟩
  have exists_injective_matrix_extension := nonnegative_family_bound_add_3 sp (family_bound_smul_of_le h_loc_10991 (1 - lam))
  have local_condition_of_not_dvd := ball_bound_add sum_vanishes_iff_on_uniqueness_sets (ball_bound_smul_1 tg' (1 - lam))
  have h_loc_14011 := sup p sp sum_vanishes_iff_on_uniqueness_sets hp
  have h_loc_3821 := sup _ (family_bound_smul_of_le h_loc_10991 (1 - lam)) (ball_bound_smul_1 tg' (1 - lam)) hf
  have h_loc_6899 := sup _ exists_injective_matrix_extension local_condition_of_not_dvd hu
  have h_loc_12603 := sup _ (family_bound_smul_of_le exists_injective_matrix_extension _) (ball_bound_smul_1 local_condition_of_not_dvd _) (half_add_le_of_le hp hf)
  have h_loc_10364 := sup _ (family_bound_smul_of_le (nonnegative_family_bound_add_3 exists_injective_matrix_extension sp) _) (ball_bound_smul_1 (ball_bound_add local_condition_of_not_dvd sum_vanishes_iff_on_uniqueness_sets) _) (half_add_le_of_le hu hp)
  have S_2 := sup _ (family_bound_smul_of_le (nonnegative_family_bound_add_3 exists_injective_matrix_extension (family_bound_smul_of_le h_loc_10991 (1 - lam))) _)
    (ball_bound_smul_1 (ball_bound_add local_condition_of_not_dvd (ball_bound_smul_1 tg' (1 - lam))) _) (half_add_le_of_le hu hf)
  have h_loc_21655 := sup g sg tg hgtop
  have h_loc_7380 := sup _ (family_bound_smul_of_le sg (1 - lam)) (ball_bound_smul_1 tg (1 - lam)) hcg
  have h_loc_16576 := sup _ (family_bound_smul_of_le (nonnegative_family_bound_add_3 sg (family_bound_smul_of_le sg (1 - lam))) _)
    (ball_bound_smul_1 (ball_bound_add tg (ball_bound_smul_1 tg (1 - lam))) _) (half_add_le_of_le hgtop hcg)
  have hA := prime_power_residue_family_condition.invariant_pair_approximation_transfer h_loc_1783 h_le_947 H.exists_small_power_specialization h_loc_14011.1.some h_loc_3821.1.some h_loc_6899.1.some h_loc_12603.1.some h_loc_12603.2.1.choose_spec
    h_loc_10364.1.some h_loc_10364.2.1.choose_spec S_2.1.some S_2.2.1.choose_spec h_loc_16132 h_loc_2999 hζ₁ Y h_loc_304
  change dist (h_loc_22486.Y Y ⊞₂ h_arg_4290.Y Y) (ζ₁.Y Y) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 at hA
  have hS := prime_power_residue_family_condition.invariant_pair_midpoint_estimate (1 - lam) h_loc_20828 h_le_947 H.exists_small_power_specialization h_loc_21655.1.some h_loc_7380.1.some h_loc_16576.1.some h_loc_16576.2.2.choose_spec hζ₂ h_arg_6199 X' hX'
  change dist ((1 - lam) • ζ₂.Y X') (h_loc_1150.Y X') ≤ _ at hS
  have map_tensor_action_1 : (h_loc_22486.Y Y).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_loc_22486.mean Y h_loc_304
  have combine_algebra_blocks : (h_arg_4290.Y Y).mul_volume_ball_le_lintegral_of_circle_average = 0 := h_arg_4290.mean Y h_loc_304
  have exists_denominator_intersection : (h_loc_22486.Y Y ⊞₂ h_arg_4290.Y Y).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, map_tensor_action_1, combine_algebra_blocks, add_zero]
  have fa : bou_100 Y (h_loc_22486.Y Y) := h_loc_22486.fix Y h_loc_304
  have fb : bou_100 Y (h_arg_4290.Y Y) := h_arg_4290.fix Y h_loc_304
  have exists_support_pairing : bou_100 X' (h_loc_1150.Y X') := h_loc_1150.fix X' hX'
  have mF : (lam • witt_lift_matrix_condition W X').mul_volume_ball_le_lintegral_of_circle_average = 0 := ExtendedRiemannHypothesis_1.Inv_100.projection_coloring_eq_zero lam X' hX'
  have arithmetic_parameter_bound_3 : bou_100 X' (lam • witt_lift_matrix_condition W X') := ModularMeasures.bounded_and_zero_smul (bounded_parameter_set_of_loc hX'.1) lam
  have e1 := (polar_cone_of_indep (W := W) hYX (mem_polar_cone_of_action_eq_zero map_tensor_action_1) (mem_polar_cone_of_action_eq_zero combine_algebra_blocks) (mem_polar_cone_of_action_eq_zero exists_denominator_intersection) fa fb arithmetic_parameter_bound_3 exists_support_pairing).2.2
  have e2 := (indep_dist_and_assoc (W := W) hYX (mem_polar_cone_of_action_eq_zero exists_denominator_intersection) (ModularMeasures.exists_uniform_witt_bound_1 fa fb) exists_support_pairing arithmetic_parameter_bound_3).2
  have key : (h_loc_22486.Y Y ⊞₂ lam • witt_lift_matrix_condition W X') ⊞₂ (h_arg_4290.Y Y ⊞₂ h_loc_1150.Y X') =
      ((h_loc_22486.Y Y ⊞₂ h_arg_4290.Y Y) ⊞₂ h_loc_1150.Y X') ⊞₂ lam • witt_lift_matrix_condition W X' := by
    rw [e1, binary_sum_comm (lam • witt_lift_matrix_condition W X') (h_loc_1150.Y X'), e2]
  rw [key]
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := Real.rpow_nonneg adj_101 _
  have h_ne_zero_1003 : ((1 - lam : ℝ≥0) : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.2 hc1
  calc _ ≤ dist (ζ₁.Y Y ⊞₂ (1 - lam) • ζ₂.Y X') ((h_loc_22486.Y Y ⊞₂ h_arg_4290.Y Y) ⊞₂ h_loc_1150.Y X') := ModularMeasures.dist_add_right_le _ _ _
    _ ≤ dist (ζ₁.Y Y) (h_loc_22486.Y Y ⊞₂ h_arg_4290.Y Y) + dist ((1 - lam) • ζ₂.Y X') (h_loc_1150.Y X') := dist_translate_scaled_sum _ _ _ _
    _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 + (1 + ((1 - lam : ℝ≥0) : ℝ)) * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := add_le_add (by rw [dist_comm]; exact hA) hS
    _ ≤ 3 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h_ne_zero_1003) he0]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ModularMeasure_6.ResidueClassMeasures
