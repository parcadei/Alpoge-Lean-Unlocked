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
public import P.FiniteBallParameterFormula_M23901
public import P.ExistsModularScaleParameters_M85940
public import P.UltrascaleSqrtErrorBound_M54800

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

theorem mul_add_two_le_cube_1 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem exists_modular_scale_threshold_2 (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      specialized_height_data (exists_algebraically_closed_lift 1 (fun _ : NormalizedWeightCoordinates κ m => q) y) ≤
        Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + neg_mul_error_bound sc 9 := by
  obtain ⟨h_arg_3977, hC⟩ := FiniteWeightSums.exists_modular_scale_parameters_2 hH
  refine ⟨h_arg_3977, fun ce hce => ?_⟩
  obtain ⟨c₀, hC⟩ := hC ce hce
  refine ⟨0, max c₀ 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS W q q₁ _ _ _ h_loc_14161 hqW h_loc_4636 hq₁ y R' D o U δ e₁ Λ e h_ne_zero_650 hD0 hD1 h_le_1001
    h_loc_24773 hδ he₁ he h_le_3902 h_le_4055 dedekind_valuation double_le_scaled_pow log_height_rat_cast_le_1 orbit_height h_loc_18341 hcell
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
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
  obtain ⟨ζ, hζ⟩ := hC C c hc0 B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS W h_le_840 h_le_1163
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_loc_7234
  have ten_101 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 hc3) hS.finite_family_condition_35
  have h_le_516 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact ten_101
  have hε0 : 0 < ε := hS.ε_pos
  have h_loc_9560 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [one_le_inv₀ hε0]; exact le_trans hS.epsilon_le_one_div_hundred (by norm_num))
  have h_le_6330 : Real.log ε⁻¹ ≤ Θ :=
    le_trans (le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)) (by linarith)) hS.scale_upper_bound_1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_loc_10017 : (m : ℝ) ≤ Θ := hS.log_eq
  have h_loc_6687 : (κ : ℝ) ≤ Θ := hS.local_log_condition
  have h_lt_659 : 0 < κ := by
    rw [hS.kappa_eq_ceil_inv_sq]; exact Nat.ceil_pos.mpr (by positivity)
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
    simp only [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have first_period_eq : (0 : ℝ) < Fintype.card (NormalizedWeightCoordinates κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast h_lt_659
    positivity
  have hσ : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ h_le_516
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 2) :=
      mul_le_mul h_loc_6687 (by linarith) (by positivity) (by linarith)
    exact h1.trans (mul_add_two_le_cube_1 h_loc_7234)
  set ScaleDominates : ℝ := Real.sqrt (m * (Real.log ε⁻¹ + 2)) with h_arg_11782
  have h_loc_3895 : 0 ≤ (m : ℝ) * (Real.log ε⁻¹ + 2) := by positivity
  have h_loc_5749 : ScaleDominates ^ 2 = m * (Real.log ε⁻¹ + 2) := Real.sq_sqrt h_loc_3895
  have h_le_6909 : 1 ≤ ScaleDominates := by
    rw [h_arg_11782, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num : (1 : ℝ) ≤ 1 * 2)
      (mul_le_mul hm1 (by linarith) (by norm_num) (by linarith)))
  have h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ h_le_516
    have h1 : ScaleDominates ≤ ScaleDominates ^ 2 := le_self_pow₀ h_le_6909 (by norm_num)
    have h2 : (m : ℝ) * (Real.log ε⁻¹ + 2) ≤ Θ * (Θ + 2) :=
      mul_le_mul h_loc_10017 (by linarith) (by positivity) (by linarith)
    rw [h_loc_5749] at h1
    exact h1.trans (h2.trans (mul_add_two_le_cube_1 h_loc_7234))
  have h_loc_3952 := fun α : NormalizedWeightCoordinates κ m => (NonnegativeSums.finite_ball_parameter_formula hS.hh hS.hη hS.complex_coordinates hε0 hS.epsilon_le_one_div_hundred hS.m_pos hS.steps_eq_ceil_log_two hS.reindex_apply_2
    α.2).2.2.2 sc.n hS.nat_abs_le_level_bound
  have h_loc_14986 : ∀ α : NormalizedWeightCoordinates κ m, profile_comparison sc.n ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η)
      ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η) ≤ ScaleDominates ^ 2 := fun α => h_loc_5749 ▸ h_loc_3952 α
  have hsq : Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) ≠ 0 := (Real.sqrt_pos.mpr first_period_eq).ne'
  have hle : Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (ζ α).toInv_100)
      (e₁ / Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m))) := by
    rw [div_mul_cancel₀ _ hsq]
    exact hcell ζ hζ
  have h_loc_21870 : ∀ X : characteristic_locus → ∀ α : NormalizedWeightCoordinates κ m, ZMod ((fun _ : NormalizedWeightCoordinates κ m => N) α), siegel_uniformization_1 X →
      isi_100 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← siegel_value_eq_of_uniformization y X hX]
    exact (NonnegativeAverage.height_le_radius_add_error h_ne_zero_650 h_le_1001 log_height_rat_cast_le_1).trans h_loc_24773
  have hlo_101 := RealComparison_1.ultrascale_sqrt_error_bound hS.exists_small_power_specialization first_period_eq.le hσ h_le_3902 h_le_4055
  have hsum : ∑ α : NormalizedWeightCoordinates κ m, profile_comparison sc.n ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η)
      ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η) ≤ Fintype.card (NormalizedWeightCoordinates κ m) * (m * (Real.log ε⁻¹ + 2)) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun α : NormalizedWeightCoordinates κ m => profile_comparison sc.n
      ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η) ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η)) (m * (Real.log ε⁻¹ + 2))
      (fun α _ => h_loc_3952 α)
    simpa [Finset.card_univ, nsmul_eq_mul] using this
  have h_loc_24654 := Real.sqrt_le_sqrt hsum
  have h_le_5989 : 0 ≤ neg_mul_error_bound sc 9 := Real.rpow_nonneg adj_101.le _
  unfold specialized_height_data
  split_ifs with hX
  · have hb := NumberFieldIntegration_1.indexed_divisibility_estimate (w := w) (sc := sc) hS.exists_small_power_specialization hσ h_le_6909 h_le_6100 (q := fun _ : NormalizedWeightCoordinates κ m => N)
      (D := fun _ : NormalizedWeightCoordinates κ m => W) (q' := fun _ : NormalizedWeightCoordinates κ m => q)
      (p' := fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η) h_loc_14986
      (fun _ => le_trans (mul_le_mul_of_nonneg_left integral_base_eq (Nat.cast_nonneg _)) hqW)
      (fun _ => le_trans (mul_le_mul_of_nonneg_left integral_base_eq (Nat.cast_nonneg _)) h_loc_14161) y h_loc_21870 hζ hle orbit_height
      hX.choose_spec
    refine hb.trans ?_
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (e₁ / Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) + rational_ultrascale_residue_scale sc / 2) * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) =
        e₁ + rational_ultrascale_residue_scale sc / 2 * Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) := by
      rw [add_mul, div_mul_cancel₀ _ hsq]
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    linarith
  · have := Real.sqrt_nonneg (Fintype.card (NormalizedWeightCoordinates κ m) * (m * (Real.log ε⁻¹ + 2)))
    linarith

end ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility
