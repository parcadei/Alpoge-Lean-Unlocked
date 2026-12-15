module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.UniformizationOfBijectiveAction_M14048
public import P.BoundedWeightedFamilyEstimate_M60266
public import P.PrimeMeasureFiniteSetBound_M23726
public import P.LeRealPowerOfPowLe_M60817
public import P.PowerScaleErrorEstimate_M19984
public import P.EtaleSolutionOfCoarsening_M28842

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter

open Classical

theorem galois_residue_rank_estimate (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (admissible_parameter_pair : ℕ) (D R o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ admissible_parameter_pair →
    (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ S : UniformModulusBoxApproximation w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.InvariantPairApproximation sc Q₁ ((RootEnumerationCertificate.exists_refined_invariant_approximation (g a)).concatenate_intervals h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      Le (combine_residue_families_1 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (siegel_family_average (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (replicate_siegel_family r (Inv_100.wei_100 fun a => (J a).toEquivariantApproximation.toInv_100)))
        (siegel_family_average (Real.toNNReal (2 / 5 * h)) admissible_parameter_pair fun v =>
      complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y))
        ((C * r * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨e1, hA⟩ := FiniteWeightDistribution.prime_measure_finite_set_bound hH hT
  obtain ⟨e2, hB⟩ := FiniteWeightDistribution.signed_pairing_scale_estimate hH hT
  obtain ⟨spe_100, hF⟩ := FiniteWeightDistribution.pairing_bound_of_residue_measure hH hT
  obtain ⟨finite_prime_condition_of_max_valuation_diff, hG⟩ := FiniteWeightDistribution.etale_solution_of_coarsening hH hT
  refine ⟨max e1 (max e2 (max spe_100 finite_prime_condition_of_max_valuation_diff)), fun ce hce => ?_⟩
  obtain ⟨C1, hA⟩ := hA ce (by omega)
  obtain ⟨card_common_zeros_le_of_not_dvd, hB⟩ := hB ce (by omega)
  obtain ⟨vanishing_of_many_curve_points_2, hF⟩ := hF ce (by omega)
  obtain ⟨exists_small_kernel_vector_3, hG⟩ := hG ce (by omega)
  refine ⟨max C1 (max card_common_zeros_le_of_not_dvd (max vanishing_of_many_curve_points_2 exists_small_kernel_vector_3)), fun C hC A => ?_⟩
  obtain ⟨c1, hA⟩ := hA C (le_trans (le_max_left _ _) hC) A
  obtain ⟨c2, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC) A
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hF⟩ := hF C (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  obtain ⟨integer_ring_criterion_of_saturation, hG⟩ := hG C (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  refine ⟨max c1 (max c2 (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 hr1 hrm hmn hlo_138 hη complex_coordinates hq h_le_6669 hq' h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 prime_bound_le dedekind_valuation double_le_scaled_pow h_loc_7180 S Q₀ Q₁ _ _ h_ne_zero_368 h_loc_3705 h_loc_19982 h_arg_11954 h_arg_11363 h_arg_744 J R' h_le_2760 h_loc_1580
  have ind_103 := fun v wed_100 => hA c (by omega) Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 hr1 hrm hmn hlo_138 hη complex_coordinates hq h_le_6669 hq' h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 prime_bound_le dedekind_valuation double_le_scaled_pow h_loc_7180 S Q₀ Q₁ h_ne_zero_368 h_loc_3705 h_loc_19982 h_arg_11954 h_arg_11363 h_arg_744 J R' h_le_2760 h_loc_1580 v wed_100
  have h_loc_13933 := fun v wed_100 => hB c (by omega) Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 hr1 hrm hmn hlo_138 hη complex_coordinates hq h_le_6669 hq' h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 prime_bound_le dedekind_valuation double_le_scaled_pow h_loc_7180 S Q₀ Q₁ h_ne_zero_368 h_loc_3705 h_loc_19982 h_arg_11954 h_arg_11363 h_arg_744 J R' h_le_2760 h_loc_1580 v wed_100
  have h_loc_21504 := fun v wed_100 => hF c (by omega) Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 hr1 hrm hmn hlo_138 hη complex_coordinates hq h_le_6669 hq' h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 prime_bound_le dedekind_valuation double_le_scaled_pow h_loc_7180 S Q₀ Q₁ h_ne_zero_368 h_loc_3705 h_loc_19982 h_arg_11954 h_arg_11363 h_arg_744 J R' h_le_2760 h_loc_1580 v wed_100
  have h_le_5782 := hG c (by omega) Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ h_loc_24702 h_loc_22189 hr1 hrm hmn hlo_138 hη complex_coordinates hq h_le_6669 hq' h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 prime_bound_le dedekind_valuation double_le_scaled_pow h_loc_7180 S Q₀ Q₁ h_ne_zero_368 h_loc_3705 h_loc_19982 h_arg_11954 h_arg_11363 h_arg_744 J R' h_le_2760 h_loc_1580
  have h_loc_15324 : ∀ i : Fin 3, marked_fiber_triple i = some (-1) ∨ marked_fiber_triple i = some (-2) ∨ marked_fiber_triple i = none := by
    intro i
    fin_cases i <;> simp [marked_fiber_triple]
  have h_loc_18580 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) h_loc_7180.1
  have log_height_linear_family : 0 < h := lt_of_lt_of_le (pow_pos h_loc_18580 c) h_loc_24702.scale_pow_le_2
  have hϖ : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  unfold siegel_family_average
  refine ExtendedRiemannHypothesis_1.FiniteIndexData.family_le_mono (ExtendedRiemannHypothesis_1.FiniteIndexData.le_smul (ExtendedRiemannHypothesis_1.FiniteIndexData.indexed_action_comparison zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) hϖ
    (fun i => ind_103 (marked_fiber_triple i) (h_loc_15324 i)) (fun i => h_loc_13933 (marked_fiber_triple i) (h_loc_15324 i))
    (fun i => h_loc_21504 (marked_fiber_triple i) (h_loc_15324 i))) 3) ?_
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [h3, add_mul]
  linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_3
