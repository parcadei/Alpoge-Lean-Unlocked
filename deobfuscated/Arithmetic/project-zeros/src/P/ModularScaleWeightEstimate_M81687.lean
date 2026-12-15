module

public import P.EqZeroOfGridVanishing_M91130
public import P.AdmissibleScaleOfSmallParameters_M09247
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.HeightLeRadiusAddError_M43701
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.CombineResidueCoordinatesBijective_M11926
public import P.InverseScaleErrorBounds_M05341
public import P.IndexedModulusApproximationBound_M10658
public import P.MeasureValLtLe_M34013
public import P.ExistsModularScaleParameters_M85940
public import P.ModularScaleParameterEstimate_M32773
public import P.CombinedModularErrorBound_M02316
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

theorem modular_scale_weight_estimate (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : NormalizedWeightCoordinates κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      cartier_image_condition y R' D o → dist_le_of_observable_family_close y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc W ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η), (∀ α, ResidueMomentBounds (ζ α)) →
        Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (ζ α).toInv_100) e₁) →
      ∀ ζ₁ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc q₁ ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η), (∀ α, ResidueMomentBounds (ζ₁ α)) →
        Le combine_residue_families_1 (exists_algebraically_closed_lift 1 (fun _ : NormalizedWeightCoordinates κ m => q) y) (Inv_100.wei_100 fun α => (ζ₁ α).toInv_100) (e₁ + e + neg_mul_error_bound sc 9) := by
  obtain ⟨h_arg_8369, hC⟩ := FiniteWeightSums.exists_modular_scale_parameters_2 hH
  obtain ⟨h_arg_4546, hF⟩ := LogarithmicWeightChoice.modular_scale_parameter_estimate hH
  refine ⟨max h_arg_8369 h_arg_4546, fun ce hce => ?_⟩
  obtain ⟨tot_100, hC⟩ := hC ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cF, hF⟩ := hF ce (le_trans (le_max_right _ _) hce)
  refine ⟨0, max (max tot_100 cF) 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS W q q₁ _ _ _ h_loc_14161 hqW h_loc_4636 hq₁ y R' D o U δ e₁ Λ e h_ne_zero_650 hD0 hD1 h_le_1001
    h_loc_24773 hδ he₁ he h_le_3902 h_le_4055 dedekind_valuation double_le_scaled_pow log_height_rat_cast_le_1 orbit_height h_loc_18341 hcell ζ₁ hζ₁
  have h_loc_19548 : tot_100 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have integral_base_eq : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_loc_19884 : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) hqW
  have h_loc_10655 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) h_loc_14161
  have h_loc_1854 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) h_loc_4636
  have h_le_840 : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (h_loc_1854.trans h_loc_19884)
  have h_le_1163 : W ≤ N := by exact_mod_cast h_loc_10655
  obtain ⟨ζ, hζ⟩ := hC C c h_loc_19548 B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS W h_le_840 h_le_1163
  obtain ⟨Q, h_ne_zero_983, h_le_3994, h_loc_21966, blo_104⟩ := hF C c hcF B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS W h_loc_10655
  haveI : NeZero Q := h_ne_zero_983
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_loc_7234
  have ten_101 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 hc3) hS.finite_family_condition_35
  have h_le_516 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact ten_101
  have h_loc_10017 : (m : ℝ) ≤ Θ := hS.log_eq
  have h_loc_6687 : (κ : ℝ) ≤ Θ := hS.local_log_condition
  have h_lt_659 : 0 < κ := by
    rw [hS.kappa_eq_ceil_inv_sq]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
    simp only [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have first_period_eq : (0 : ℝ) < Fintype.card (NormalizedWeightCoordinates κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast h_lt_659
    positivity
  have hσ : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ h_le_516
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_loc_6687 (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_le_3549 := analytic_matrix_modulus_bound (q' := fun _ : NormalizedWeightCoordinates κ m => q) (q₁' := fun _ : NormalizedWeightCoordinates κ m => q₁) y
    (Inv_100.wei_100 fun α => (ζ α).toInv_100) (hcell ζ hζ) orbit_height hS.exists_small_power_specialization hσ (fun _ => h_loc_14161) (fun _ => h_loc_4636)
    (fun _ => le_trans h_loc_4636 h_loc_19884)
  have h_loc_1594 : (q₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left integral_base_eq (Nat.cast_nonneg _)) (le_trans h_loc_4636 h_loc_19884)
  have h_loc_19040 := indexed_modulus_approximation_bound (q := fun _ : NormalizedWeightCoordinates κ m => W) (q' := fun _ : NormalizedWeightCoordinates κ m => q₁)
    (Q := fun _ : NormalizedWeightCoordinates κ m => Q) (a := fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η)
    (fun _ => h_loc_1594) (fun _ => h_le_3994) (fun _ => h_loc_21966) hS.exists_small_power_specialization hσ (fun α => (blo_104 α).some) hζ hζ₁
  have h3 := le_of_square_corner_bounds h_le_3549 h_loc_19040
  have hlo_101 := NonnegativeReal.combined_modular_error_bound hS.exists_small_power_specialization first_period_eq.le hσ h_le_3902 h_le_4055
  exact family_le_mono h3 (by linarith)

end ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility
