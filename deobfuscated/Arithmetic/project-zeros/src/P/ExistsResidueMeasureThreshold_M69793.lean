module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M83958
public import P.ConcatenateIntervalsSmul_M00426
public import P.AnalyticMatrixBoundsMono_M33598

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem exists_residue_measure_threshold (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ Y : RationalBoxApproximation_1 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2))
      (fun α => root_enumeration_1 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em,
    dist_le_of_observable_family_close (box_siegel_family q₁ Y.y) WeightedIrreducibilityBounds (10 * h_arg_11968 + 300) (10 * em) := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have ten_101 : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 hc) H.step.pow_le
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) ten_101
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_5806) ten_101
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact ten_101
  have tan_101 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_ne_zero_1000 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have hle_124 : 0 ≤ Real.log q := Real.log_nonneg tan_101
  have h_loc_4636 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_ne_zero_1000.le (one_le_pow₀ pol_110)) H.family_eq
  have h_loc_21928 : Real.log q₁ ≤ Real.log q := Real.log_le_log h_ne_zero_1000 h_loc_4636
  have hsum : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ WeightedIrreducibilityBounds := by
    rw [H.scale_eq_small_power]
    calc (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.measure_eq_1 hle_124 (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have h_le_1926 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ WeightedIrreducibilityBounds :=
    le_trans (mul_le_mul_of_nonneg_left h_loc_21928 (Nat.cast_nonneg _)) hsum
  have h_loc_14297 := analytic_matrix_bounds_corner_lift (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (θ := 1 / 10)
    (by rw [div_le_one (by norm_num)]; norm_num) Y.mod
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_le_1926)
  have eval2_smul_of_is_homogeneous := analytic_matrix_bounds_smul_1 10 h_loc_14297
  refine analytic_matrix_bounds_mono eval2_smul_of_is_homogeneous ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3
