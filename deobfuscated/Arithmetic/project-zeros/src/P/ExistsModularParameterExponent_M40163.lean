module

public import P.EqZeroOfGridVanishing_M91130
public import P.MemBallIntervalIff_M72078
public import P.AdmissibleScaleOfSmallParameters_M09247
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.AnalyticMatrixBoundsMono_M33598
public import P.ExistsScaledWeightsWithLogBound_M37621
public import P.InvariantFamilyExtension_M19419
public import P.InverseScaleErrorBounds_M05341
public import P.UniformWeightScaleEstimate_M27595

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteLogWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Base

theorem exists_modular_parameter_exponent (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : NormalizedWeightCoordinates κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      cartier_image_condition y R' D o → dist_le_of_observable_family_close y S Λ e →
      siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc W ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η), (∀ α, ResidueMomentBounds (ζ α)) →
        Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (ζ α).toInv_100) e₁) →
      dist_le_of_observable_family_close (Inv_100.smul 5 (square_corner_bounds_lift (1 / 5) (fun _ : NormalizedWeightCoordinates κ m => W) y)) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) := by
  refine ⟨0, fun ce _ => ⟨0, 4000, fun C c _ hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ H W _ h_loc_14161 _ y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ h_le_3902 _ hS _ _ _
    hMod _ _
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.hundred_le_theta
  have h_loc_7234 : (100 : ℝ) ≤ Θ := H.hundred_le_theta
  have ten_101 : Θ ^ 4000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 hc) H.finite_family_condition_35
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) ten_101
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_5806) ten_101
  have key : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact ten_101
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h_ne_zero_699 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have h_le_2168 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_loc_10655 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_ne_zero_699.le (one_le_pow₀ pol_110)) h_loc_14161
  have h_le_1078 : Real.log W ≤ Real.log N := Real.log_le_log h_ne_zero_699 h_loc_10655
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.log_eq
    have hκ : (κ : ℝ) ≤ Θ := H.local_log_condition
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_loc_10212 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_le_5243 : Real.log N ≤ Θ := H.period_index_le_exp
    calc (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * Real.log N ≤ (Θ * (2 * Θ)) * Θ :=
          mul_le_mul hcard h_le_5243 h_le_2168 (by positivity)
      _ = Θ ^ 3 * 2 := by ring
      _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Θ ^ 4 := by ring
      _ ≤ _ := key
  have h_loc_7833 : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * Real.log W ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left h_le_1078 (Nat.cast_nonneg _)) h_loc_10212
  have h_loc_19431 := analytic_matrix_bounds_mono_1 hMod h_le_3902 hS
  have h_loc_14297 := analytic_matrix_bounds_corner_lift (q' := fun _ : NormalizedWeightCoordinates κ m => W) (θ := 1 / 5)
    (by rw [div_le_one (by norm_num)]; norm_num) h_loc_19431
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_loc_10212)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_loc_7833)
  have eval2_smul_of_is_homogeneous := analytic_matrix_bounds_smul_1 5 h_loc_14297
  refine analytic_matrix_bounds_mono eval2_smul_of_is_homogeneous ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end ExtendedRiemannHypothesis_1.Base.FiniteLogWeights
