module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M83958
public import P.ConcatenateIntervalsSmul_M00426
public import P.ExistsUniformModulusConstants_M59026
public import P.ExistsUniformFiniteFamilyConstants_M20420
public import P.WeightedErrorScaleBound_M18587
public import P.AffineRelationSystemMap_M45887
public import P.OrbitScaleEstimate_M01949
public import P.ExistsResidueMeasureThreshold_M69793
public import P.ResidueConditionMono_M52460
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SeparatedScaleBounds_M23067

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem exists_uniform_modulus_constants_1 (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 0 < β → β ≤ 1 / 500 →
    0 < η → η ≤ 1 / 10000 → 1 ≤ r → residue_family_bound η m g → (∀ α k, scale_index_condition η β k → r ≤ g α k) → k₀ ≤ 0 → (m : ℝ) ≤ sc.n →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ → Real.log q ≤ Θ →
    1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → WeightedIrreducibilityBounds = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_arg_11968 → 0 ≤ e → e ≤ 1 → h_arg_11968 ≤ sc.T ^ (1 / 100 : ℝ) →
    RationalBoxApproximation_1 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2))
      (fun α => root_enumeration_1 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∃ S : RootScaleBounds w sc h η β r σ₀ q q₁ (fun α => root_enumeration r (g α.1) α.2) k₀ (10 * (D + sc.T ^ c))
        (10 * R + Θ ^ C) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1)))) (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T)
        (10 * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (C * δ₁ + C * em + prime_power_residue_family_condition.neg_mul_error_bound sc 9) WeightedIrreducibilityBounds (10 * h_arg_11968 + 300) (10 * em),
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), ResidueCellEstimate w sc q ((root_enumeration r (g α.1) α.2).concatenate_intervals h η),
        (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) ∧
        SquareCornerBounds S.y (Inv_100.wei_100 fun α => (ζ α).toInv_100)
          ((10 * e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_arg_12463, C₁, h₁⟩ := FiniteLogSums_3.exists_uniform_modulus_constants hH
  obtain ⟨h_arg_14243, C₂, h₂⟩ := FiniteLogSums_3.exists_uniform_finite_family_constants hH
  obtain ⟨h_arg_10857, h₃⟩ := FiniteLogSums_3.exists_ball_measure_threshold hH
  obtain ⟨h_arg_10018, C₄, h₄⟩ := FiniteLogSums_3.exists_uniform_weight_constants hH
  obtain ⟨h_arg_1047, C₅, h₅⟩ := FiniteLogSums_3.orbit_scale_estimate hH
  obtain ⟨h_arg_3188, h₆⟩ := FiniteLogSums_3.exists_residue_measure_threshold hH
  refine ⟨h_arg_12463 + h_arg_14243 + h_arg_10857 + h_arg_10018 + h_arg_1047 + h_arg_3188, max (max C₁ C₂) (max (max C₄ C₅) 1), le_trans (le_max_right _ _) (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨h_loc_8047, hle_110⟩ := h₅ ce (by omega)
  obtain ⟨c₆, h_loc_502⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆, ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em hS hSt hβ hβ' hη complex_coordinates hr h_linIndep_45 h_mem_156 hk
    hm parabolic_lie_automorphism_exp_of_nilpotent_ad hq₁ h_arg_9241 hlq hR₁ hR eva_108 hrn h_loc_22687 h_loc_8654 hD h_loc_21922 ho hδ hU₁ hU₂ hδ₁ hem h_le_7423 he₀ he₁ hΛ Y
  have H : FiniteLogSums_3.CubicSplittingHeightData ce (c₁ + c₂ + c₃ + c₄ + h_loc_8047 + c₆) Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em :=
    ⟨hS, hSt, hβ, hβ', hη, complex_coordinates, hr, h_linIndep_45, h_mem_156, hk, hm, parabolic_lie_automorphism_exp_of_nilpotent_ad, hq₁, h_arg_9241, hlq, hR₁, hR, eva_108, hrn, h_loc_22687, h_loc_8654, hD, h_loc_21922,
      ho, hδ, hU₁, hU₂, hδ₁, hem, h_le_7423, he₀, he₁, hΛ⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hSt.ge
  have hC₁ : C₁ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_loc_13704 : C₄ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_le_3560 : C₅ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨ζ, hζ, h_loc_19040⟩ := k₃ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
  refine ⟨{
    le_mul_successive_sub := fun α j k => FiniteLogSums_3.root_count_drop_bound r hr (g α.1) α.2 j k
    bound_eq := fun α j k => FiniteLogSums_3.root_count_le_certificate r hη k₀ (g α.1) (fun k hk => h_linIndep_45.2 α.1 k hk) α.2 j k
    index_compatibility := fun α j k hk => FiniteLogSums_3.root_count_zero_of_not_admissible_1 r (g α.1) (fun k hk => h_linIndep_45.2 α.1 k hk) α.2 j k hk
    index_eq_1 := fun α j k hk => FiniteLogSums_3.root_count_eq_separator r hr (g α.1) α.2 j k (h_mem_156 α.1 k hk)
    y := FiniteLogSums_3.box_siegel_family q₁ Y.y
    rat := FiniteIndexData.cartier_image_condition_mono (k₁ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ hC₁; linarith) le_rfl le_rfl
    exists_uniform_weight_power_bound := le_trans (k₂ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y)
      (mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg _))
    abv := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.residue_condition_mono (by
        have := mul_le_mul_of_nonneg_right h_loc_13704 (Nat.cast_nonneg (α := ℝ) r)
        linarith) le_rfl
      (k₄ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y)
    upper := fun ζ₁ hζ₁ => FiniteIndexData.family_le_mono
      (hle_110 _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y ζ₁ hζ₁) (by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h₁' := mul_le_mul_of_nonneg_right h_le_3560 hδ₁
        have h₂' := mul_le_mul_of_nonneg_right h_le_3560 hem
        linarith)
    mod := h_loc_502 _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
    family_eq := hq₁ }, ζ, hζ, h_loc_19040⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition
