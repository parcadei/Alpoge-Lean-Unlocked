module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ExistsUniformModulusConstants_M37109
public import P.ExistsUniformFiniteFamilyConstants_M66881
public import P.ExistsBallMeasureThreshold_M62665
public import P.ResidueConditionMono_M83468
public import P.BijectiveCombineResidues_M37787
public import P.ExistsResidueMeasureThreshold_M36219
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem exists_uniform_scale_constants_1 (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → RootEnumerationCertificate)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n →
    (∀ α, (a α).AffineRelationSystem m 0 (integer_scale η)) → (∀ α, (b α).AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q₂ : ℝ) * sc.T ^ 10 ≤ q →
    (q₁' : ℝ) * sc.T ^ 10 ≤ q₁ → (q₁' : ℝ) * sc.T ^ 10 ≤ q₂ → (q₃ : ℝ) * sc.T ^ 10 ≤ q₁' → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    Real.log q ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ → 0 ≤ D → D ≤ h * sc.T → WeightedIrreducibilityBounds = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_arg_11968 → 0 ≤ e → e ≤ 1 → h_arg_11968 ≤ sc.T ^ (1 / 100 : ℝ) →
    RationalBoxApproximation_1 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    Nonempty (ModularRootFamilyData w sc h η σ q q₂ q₃ a b (1 / 2) (1 / 2) (D + sc.T ^ c) (R + Θ ^ C)
      (o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card σ)) (e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9)
      (C * δ₁ + C * em + prime_power_residue_family_condition.neg_mul_error_bound sc 9) WeightedIrreducibilityBounds (h_arg_11968 + 20) em) := by
  obtain ⟨h_arg_12463, C₁, h₁⟩ := ResidueWeights_2.exists_uniform_modulus_constants hH
  obtain ⟨h_arg_14243, C₂, h₂⟩ := ResidueWeights_2.exists_uniform_finite_family_constants hH
  obtain ⟨h_arg_10857, h₃⟩ := ResidueWeights_2.exists_ball_measure_threshold hH
  obtain ⟨h_arg_10018, h₄⟩ := ResidueWeights_2.exists_uniform_weight_constants hH
  obtain ⟨h_arg_1047, C₅, h₅⟩ := ResidueWeights_2.orbit_scale_estimate hH
  obtain ⟨h_arg_3188, h₆⟩ := ResidueWeights_2.exists_residue_measure_threshold hH
  refine ⟨h_arg_12463 + h_arg_14243 + h_arg_10857 + h_arg_10018 + h_arg_1047 + h_arg_3188, max (max C₁ C₅) (max C₂ 1), (le_max_right C₂ 1).trans (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨h_loc_8047, hle_110⟩ := h₅ ce (by omega)
  obtain ⟨c₆, h_loc_502⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆, ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em
    x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two differential_criterion_of_chordal_bounds index_le_threshold scaled_height_le_dyadic_bound scaled_sq_le_base_constant scaled_product_le_constant scaled_sum_le_degree triple_pow_le_dyadic weighted_card_sum_le_volume pow_mul_pow_le scaled_initial_volume_le_volume scaled_volume_le_two_pow triple_pow_le_index weight_sum_mul_index_le two_pow_mul_index_le transfer_le_scale transfer_sq_le_pow constant_le_z log_shift_pow_le_lambda log_sq_bound_le_kt weighted_transfer_product_le two_pow_mul_scale_pow_le constant_mul_initial_le sq_mul_lam_mul_le_two_pow two_le_transfer h_arg_367 h_arg_2929 h_le_1788 h_arg_12880 Y
  have H : ResidueWeights_2.CubicSplittingHeightData ce (c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆) Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁
      WeightedIrreducibilityBounds h_arg_11968 em :=
    ⟨x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds, index_le_threshold, scaled_height_le_dyadic_bound, scaled_sq_le_base_constant, scaled_product_le_constant, scaled_sum_le_degree, triple_pow_le_dyadic, weighted_card_sum_le_volume, pow_mul_pow_le, scaled_initial_volume_le_volume, scaled_volume_le_two_pow, triple_pow_le_index, weight_sum_mul_index_le, two_pow_mul_index_le, transfer_le_scale, transfer_sq_le_pow, constant_le_z, log_shift_pow_le_lambda, log_sq_bound_le_kt, weighted_transfer_product_le, two_pow_mul_scale_pow_le, constant_mul_initial_le, sq_mul_lam_mul_le_two_pow, two_le_transfer, h_arg_367, h_arg_2929, h_le_1788, h_arg_12880⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) deformed_anticommutator.ge
  obtain ⟨h_arg_13010, h_arg_11793, h_loc_3135, h_loc_11328, h_loc_19040⟩ := k₃ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
  exact ⟨{
    y := prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) (fun _ : σ => q₂) Y.y
    rat := FiniteIndexData.cartier_image_condition_mono (k₁ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ ((le_max_left C₁ C₅).trans (le_max_left _ (max C₂ 1))); linarith) le_rfl le_rfl
    exists_uniform_weight_power_bound := (k₂ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₂ 1).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    mab_100 := ⟨h_arg_13010, h_arg_11793, h_loc_3135, h_loc_11328, h_loc_19040⟩
    abv := k₄ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
    upper := fun ζ hζ => FiniteIndexData.family_le_mono (hle_110 _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y ζ hζ) (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h₁' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) sq_mul_lam_mul_le_two_pow
      have h₂' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) two_le_transfer
      linarith)
    mod := h_loc_502 _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y }⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
