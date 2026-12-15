module
public import P.EqZeroOfGridVanishing_M91130
public import P.ConcatenateEqFiniteBallProfile_M69944
public import P.SiegelScaleEstimate_M48164
public import P.TransformEqIffRestrictionEq_M82399
public import P.InvariantPairEstimate_M07945
public import P.UniformizationOfBijectiveAction_M14048
public import P.BoundedWeightedFamilyEstimate_M60266
public import P.MatrixLogRangeEstimate_M03510

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteWeightBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem exists_projection_scale_thresholds (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ BoundedProjectionData : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, com_125.profile_comparison sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.InvariantPairApproximation sc q (a φ),
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), weight_encoding_condition BoundedProjectionData 𝓔 N →
      (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : marked_geometric_fiber, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) ((R : ℝ) / (nonnegative_scale_2 h : ℝ)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  obtain ⟨ChainMatrixConditions, hCf⟩ := ExtendedRiemannHypothesis_1.Filter.MatrixMeasure_2.matrix_log_range_estimate
  refine ⟨0, fun ce _ BoundedProjectionData => ⟨ChainMatrixConditions + BoundedProjectionData + 3, fun C hC => ⟨0, fun c _ => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS e q _ _ _ _ _ a _ _ 𝓔 h_loc_20222 _ v wed_100
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) hS.exists_normal_closure_valuations.scale_pow_le_2
  have h_le_3767 : (0 : ℝ) < Θ := by linarith [hS.hundred_le_theta]
  have h_le_4500 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.hundred_le_theta])
  have h_loc_3903 : Real.log sc.T ≤ Θ := by
    have := hS.linear_relation
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith [Real.log_nonneg h_le_3732]
  have h_loc_1322 : (BoundedProjectionData : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show BoundedProjectionData ≤ C by omega)) hS.finite_weight_condition_5
  have h_le_1350 : Θ + 3 * (Θ * Real.log Θ) ≤ Θ ^ 2 := by
    have hs : Real.sqrt Θ ^ 2 = Θ := Real.sq_sqrt h_le_3767.le
    have h_le_5896 : 10 ≤ Real.sqrt Θ := by
      have := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ Θ by linarith [hS.hundred_le_theta])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have h_le_6185 : Real.log Θ ≤ 2 * Real.sqrt Θ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h_le_3767)
      rw [Real.log_sqrt h_le_3767.le] at h1
      linarith
    have a1 := mul_le_mul_of_nonneg_left h_le_6185 h_le_3767.le
    have a2 := mul_le_mul_of_nonneg_left h_le_5896 (mul_nonneg h_le_3767.le (Real.sqrt_nonneg Θ))
    have a3 : Θ * Real.sqrt Θ * Real.sqrt Θ = Θ ^ 2 := by rw [mul_assoc, ← sq, hs]; ring
    have le_one_sub_inv_mul : Θ ≤ Θ * Real.sqrt Θ := le_mul_of_one_le_right h_le_3767.le (by linarith)
    linarith
  have h_le_4296 : Real.log ((N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData) ≤ Θ ^ 2 := by
    rcases eq_or_ne ((N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData) 0 with h0 | h0
    · rw [h0, Real.log_zero]
      positivity
    · obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
      rw [Real.log_mul h12 h3, Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
      have hCs : (BoundedProjectionData : ℝ) ≠ 0 := fun hc => h2 (by rw [hc]; exact zero_pow (by have := hS.m_pos; omega))
      have h_le_5865 : (0 : ℝ) < BoundedProjectionData := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCs)
      have h_le_3266 : Real.log BoundedProjectionData ≤ Real.log Θ := Real.log_le_log h_le_5865 h_loc_1322
      have h_le_3811 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg κ) (Nat.cast_nonneg m) : (0 : ℝ) ≤ κ * m) with hz | hz
        · rw [← hz, Real.log_zero]
          linarith
        · calc Real.log ((κ : ℝ) * m) ≤ Real.log (Θ * Θ) :=
                Real.log_le_log hz (mul_le_mul hS.local_log_condition hS.log_eq (Nat.cast_nonneg _) h_le_3767.le)
            _ = 2 * Real.log Θ := by rw [Real.log_mul h_le_3767.ne' h_le_3767.ne']; ring
      have t1 := mul_le_mul_of_nonneg_left h_le_3266 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have t2 := mul_le_mul_of_nonneg_right hS.log_eq h_le_4500
      have matrix_submodule_bound_combined := mul_le_mul_of_nonneg_left h_le_3811 (Nat.cast_nonneg BoundedProjectionData : (0 : ℝ) ≤ BoundedProjectionData)
      have integral_base_of_positive_level := mul_le_mul_of_nonneg_right h_loc_1322 (show 0 ≤ 2 * Real.log Θ by linarith)
      linarith [hS.period_index_le_exp]
  have h_le_1001 : 0 < prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_pos_of_pos adj_101 _
  have h_le_1058 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have hlo : Real.log (prime_power_residue_family_condition.neg_mul_error_bound sc 5)⁻¹ ≤ Θ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [Real.log_inv, Real.log_rpow adj_101]
    linarith [Real.log_nonneg pol_110]
  have hϖ : (nonnegative_scale_2 h : ℝ) = 2 / 5 * h := by
    unfold nonnegative_scale_2
    exact Real.coe_toNNReal _ (by linarith)
  have h_ne_zero_1094 : (0 : ℝ) < nonnegative_scale_2 h := by rw [hϖ]; linarith
  have hR : Θ ^ ChainMatrixConditions * (1 + Real.log (prime_power_residue_family_condition.neg_mul_error_bound sc 5)⁻¹) ≤ (R : ℝ) / (nonnegative_scale_2 h : ℝ) := by
    calc Θ ^ ChainMatrixConditions * (1 + Real.log (prime_power_residue_family_condition.neg_mul_error_bound sc 5)⁻¹) ≤ Θ ^ ChainMatrixConditions * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hS.hundred_le_theta]) (pow_nonneg h_le_3767.le _)
      _ = Θ ^ (ChainMatrixConditions + 2) := by ring
      _ ≤ Θ ^ C := pow_le_pow_right₀ (by linarith [hS.hundred_le_theta]) (by omega)
      _ ≤ (R : ℝ) / (nonnegative_scale_2 h : ℝ) := by
          rw [le_div_iff₀ h_ne_zero_1094]
          linarith [hS.five_mul_le_radius]
  exact hCf w 𝓔 Θ _ hS.hundred_le_theta hS.local_log_condition hS.log_eq h_loc_20222.2.2 h_le_4296 (prime_power_residue_family_condition.neg_mul_error_bound sc 5) h_le_1001 h_le_1058 _ hR v wed_100

end ExtendedRiemannHypothesis_1.Base.FiniteWeightBounds
