module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M71756
public import P.SquareCornerBoundsMap_M16091
public import P.NormLeDistAddNorm_M65007
public import P.ProfileSelfLe_M68962

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem exists_uniform_finite_family_constants (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C : ℝ), ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → RootEnumerationCertificate)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ Y : RationalBoxApproximation_1 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em,
    specialized_height_data (prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) (fun _ : σ => q₂) Y.y) ≤ C * Real.sqrt ((m + 1) * Fintype.card σ) := by
  refine ⟨0, 2, fun ce _ => ⟨0, fun c _ => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
  refine (FiniteResidueRing_1.height_half_corner_le (q' := fun _ : σ => q₂) Y.y).trans ?_
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.exists_normal_closure_valuations.scale_pow_le_2
  have h_le_3447 : η ≤ 1 / 50 := le_trans H.step.error_le_inv_two_pow (by norm_num)
  have hmn : m ≤ sc.n := by exact_mod_cast H.nat_abs_le_level_bound
  have hs0 : 0 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : characteristic_locus → Box fun _ : σ => q, siegel_uniformization_1 X
  · obtain ⟨X, hX⟩ := hex
    obtain ⟨ζ, hζ, hN⟩ := Y.mab_100
    rw [siegel_value_eq_of_uniformization _ X hX]
    have h1 := FiniteResidueRing_1.norm_le_dist_add_norm (Y.y.Y X) ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X)
    have h2 := hN X hX
    have h3 := ResidueDistribution_4.affine_root_family_bound hT hh H.step.coeff_gap_sub_one h_le_3447 hmn H.box_parametrization_affine_relations ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hc : (Fintype.card σ : ℝ) ≤ (m + 1) * Fintype.card σ := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    have h5 : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right H.linear_count_le_log_cube (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
            rw [one_mul]
            exact Real.sqrt_le_sqrt hc
    linarith
  · have h0 : specialized_height_data Y.y = 0 := by
      unfold specialized_height_data
      rw [dif_neg hex]
    rw [h0]
    positivity

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2
