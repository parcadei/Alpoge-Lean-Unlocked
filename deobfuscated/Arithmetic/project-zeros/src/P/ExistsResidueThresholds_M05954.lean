module

public import P.ValuationComparisonOfLinearForms_M42529
public import P.AdjointInvariantProjector_M93831
public import P.SiegelScaleBounds_M04396
public import P.RationalBoxApproximation_M51188
public import P.ExistsRootCertificateThreshold_M94518
public import P.ResidueConditionMono_M52460
public import P.SeparatedScaleBounds_M23067
public import P.SiegelBoxScaleBound_M66101
public import P.ExistsWeightThresholds_M87567
public import P.SqrtSumSqConst_M86808

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteResidueFamilies

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

theorem exists_residue_thresholds (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → RootEnumerationCertificate) (U : ℝ),
    FiniteScaleEstimates.UltrascaleStepBounds ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : RationalBoxApproximation w sc h η P (fun _ => 2 ^ e) D R o ε,
      prime_power_residue_family_condition.siegel_scale_bounds sc (fun α => (P α).concatenate_intervals h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ y : Inv_100 w (∀ k : τ × Fin N, ZMod (2 ^ e)),
      cartier_image_condition y (Θ ^ 5 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.InvariantPairApproximation sc (2 ^ e) ((P α).concatenate_intervals h η)) (X : characteristic_locus → ∀ k : τ × Fin N, ZMod (2 ^ e)), siegel_uniformization_1 X →
        dist (y.Y X) (w.invariant_pair_value N J fun k ω => X ω k) ≤
          (ε + prime_power_residue_family_condition.neg_mul_error_bound sc 6) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      prime_power_residue_family_condition.siegel_scale_bounds sc (fun k : τ × Fin N => (P k.1).concatenate_intervals h η) y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  obtain ⟨h_arg_12463, H₁⟩ := FiniteWeights_10.exists_weight_thresholds hH
  obtain ⟨h_arg_14243, H₂⟩ := FiniteScaleEstimates.exists_root_certificate_threshold hH 0
  obtain ⟨h_arg_10857, H₃⟩ := FiniteScaleEstimates.root_enumeration_bound 0
  refine ⟨max h_arg_12463 (max h_arg_14243 h_arg_10857), fun ce hce => ?_⟩
  obtain ⟨c₁, H₁'⟩ := H₁ ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, H₂'⟩ := H₂ ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_arg_8139⟩ := H₃ ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max c₁ (max c₂ c₃), fun c hc => ?_⟩
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 h_loc_9999 hlo_118 h_loc_5105 h_le_1001 h_le_8337 hε0 congruent_one_pow prime_bound_le hU s h_loc_18341
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have log_height_linear_family : 0 < h := lt_of_lt_of_le (pow_pos adj_101 _) hN.exists_normal_closure_valuations.scale_pow_le_2
  obtain ⟨exists_small_power_specialization, -⟩ := h_arg_8139 c (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ
    M N e P (fun _ => e) U log_height_linear_family hN.step.coeff_gap_sub_one (by linarith [hN.step.error_le_inv_two_pow]) hN
  obtain ⟨-, -, -, h_mem_1557, h_loc_13823, h_loc_728, -⟩ :=
    H₂' c (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ M N e P (fun _ => e) U hN
  obtain ⟨s', h_arg_10545, h_arg_7114⟩ := H₁' c (le_trans (le_max_left _ _) hc) Θ B x w sc h η n m τ M N e P U hN hD0 h_loc_9999 hlo_118
    h_loc_5105 h_le_1001 h_le_8337 hε0 congruent_one_pow prime_bound_le hU s h_loc_18341
  have hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.InvariantPairApproximation sc Q ((P α).concatenate_intervals h η)) := fun α =>
    ⟨2 ^ (e + 2 * sc.n), inferInstance, (h_loc_13823 α).1, (h_loc_13823 α).2.2.2,
      h_mem_1557 α (2 ^ (e + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have h_le_191 : 2 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h2 : 2 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg adj_101.le, ← Real.sqrt_eq_rpow, div_le_iff₀ adj_101]
      have hs : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt adj_101.le
      have h_le_5896 : 10 ≤ Real.sqrt sc.T := by
        rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [sc.hundred_le_thirtieth_power])
      have h_lt_710 : 0 < Real.sqrt sc.T := by linarith
      have h_loc_23778 : (Real.sqrt sc.T)⁻¹ * sc.T = Real.sqrt sc.T := by
        rw [inv_mul_eq_div, div_eq_iff h_lt_710.ne']
        exact hs.symm
      rw [h_loc_23778]
      linarith
    linarith
  have h_le_4950 : o₁ sc ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  refine ⟨FiniteResidues_1.invariant_siegel_power N s.y, ?_, fun J X hX => ?_, ?_⟩
  · have := cartier_image_reindex (FiniteIndexData.uniform_fibers_of_equiv (FiniteResidues_1.swap_residue_indices N τ (2 ^ e))) s'.rat
    rw [h_arg_10545] at this
    exact this
  · refine (ResidueRepresentatives_1.dyadic_box_approximation_bound exists_small_power_specialization N s hε0 (h_loc_728 (Classical.arbitrary τ)) hQ J X hX).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have := FiniteResidues_1.siegel_box_scale_bound (p := fun α => (P α).concatenate_intervals h η) h_arg_7114
    rw [h_arg_10545] at this
    exact residue_condition_mono le_rfl (by linarith) this

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteResidueWeights.FiniteResidueFamilies
