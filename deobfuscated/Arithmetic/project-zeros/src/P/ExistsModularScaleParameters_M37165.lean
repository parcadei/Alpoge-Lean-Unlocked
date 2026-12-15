module

public import P.ModularScaleFinsetBound_M38338
public import P.MulAddTwoLeCube_M14555
public import P.RootCertificateAffineRelation_M38432
public import P.ModularScaleWeightEstimate_M81687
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

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

theorem exists_modular_scale_parameters_1 (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R → ∀ β : ℝ, β ≤ 1 / 20 →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : NormalizedWeightCoordinates κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      cartier_image_condition y R' D o → dist_le_of_observable_family_close y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc W ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η), (∀ α, ResidueMomentBounds (ζ α)) →
        Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (ζ α).toInv_100) e₁) →
      ∃ I : RootScaleBounds (w := w) sc h η β m (Fin κ) q q₁ (fun α => root_enumeration_certificate_at_scale η m α.2) (-(kl : ℤ))
          (D + sc.T ^ c) (R' + Θ ^ C) (o + sc.T ^ (-(49 / 50 : ℝ)))
          (Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + neg_mul_error_bound sc 9)
          (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + neg_mul_error_bound sc 2)
          ((e₁ + e + neg_mul_error_bound sc 9) / Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)))
          (sc.T ^ (1 / 1000 : ℝ)) 2 0,
        I.y = exists_algebraically_closed_lift 1 (fun _ => q) y := by
  obtain ⟨a₁, hA₁⟩ := absolute_value_valuation_compatibility.modular_scale_finset_bound hH
  obtain ⟨a₂, hA₂⟩ := absolute_value_valuation_compatibility.exists_modular_scale_threshold_2 hH
  obtain ⟨a₃, h_loc_3071⟩ := absolute_value_valuation_compatibility.modular_scale_family_estimate hH
  obtain ⟨a₄, h_loc_11312⟩ := absolute_value_valuation_compatibility.modular_scale_weight_estimate hH
  refine ⟨max (max a₁ a₂) (max a₃ a₄), fun ce hce => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA₁ ce (by omega)
  obtain ⟨C₂, c₂, h₂⟩ := hA₂ ce (by omega)
  obtain ⟨C₃, c₃, h₃⟩ := h_loc_3071 ce (by omega)
  obtain ⟨C₄, c₄, h₄⟩ := h_loc_11312 ce (by omega)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), max (max (max c₁ c₂) (max c₃ c₄)) 4000, ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS β hβ W q q₁ _ _ _ h_loc_14161 hqW h_loc_4636 hq₁ y R' D o U δ e₁ Λ e hR' hD0 h_loc_17854
    ho h_loc_24773 hδ he₁ he hΛ hle_115 dedekind_valuation double_le_scaled_pow log_height_rat_cast_le_1 orbit_height h_loc_18341 height_linear_forms_le
  have P₁ := h₁ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS W q q₁ h_loc_14161 hqW h_loc_4636 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_loc_17854 ho h_loc_24773 hδ he₁ he hΛ hle_115 dedekind_valuation double_le_scaled_pow log_height_rat_cast_le_1 orbit_height h_loc_18341 height_linear_forms_le
  have P₂ := h₂ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS W q q₁ h_loc_14161 hqW h_loc_4636 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_loc_17854 ho h_loc_24773 hδ he₁ he hΛ hle_115 dedekind_valuation double_le_scaled_pow log_height_rat_cast_le_1 orbit_height h_loc_18341 height_linear_forms_le
  have P₃ := h₃ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS W q q₁ h_loc_14161 hqW h_loc_4636 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_loc_17854 ho h_loc_24773 hδ he₁ he hΛ hle_115 dedekind_valuation double_le_scaled_pow log_height_rat_cast_le_1 orbit_height h_loc_18341 height_linear_forms_le
  have P₄ := h₄ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS W q q₁ h_loc_14161 hqW h_loc_4636 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_loc_17854 ho h_loc_24773 hδ he₁ he hΛ hle_115 dedekind_valuation double_le_scaled_pow log_height_rat_cast_le_1 orbit_height h_loc_18341 height_linear_forms_le
  have hκ : 0 < κ := by
    rw [hS.kappa_eq_ceil_inv_sq]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hS.ε_pos) 2)
  have hM : 0 < Real.sqrt (Fintype.card (NormalizedWeightCoordinates κ m)) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨((⟨0, hκ⟩ : Fin κ), (0 : Fin (m + 1)))⟩)
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_5243 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
    simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  have h4 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc : Θ ^ (4000 : ℝ) ≤ sc.T := by
      have h' : Θ ^ (4000 : ℝ) ≤ Θ ^ ((max (max (max c₁ c₂) (max c₃ c₄)) 4000 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h_le_5806 (by exact_mod_cast (le_max_right _ _))
      rw [Real.rpow_natCast] at h'
      exact le_trans h' hS.finite_family_condition_35
    calc Θ ^ 4 = (Θ ^ (4000 : ℝ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_mul (by linarith), show (4000 : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg h_le_3767 _) hc (by norm_num)
  have height_bound_prod : Real.log (∏ _α : NormalizedWeightCoordinates κ m, (N : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have h_loc_6687 : (κ : ℝ) ≤ Θ := hS.local_log_condition
    have h_loc_10017 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.log_eq]
    have h3 : 0 ≤ Θ ^ 3 := pow_nonneg h_le_3767 3
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.period_index_le_exp h_le_5243 (mul_nonneg h_le_3767 (by linarith))
          exact mul_le_mul h_loc_6687 h_loc_10017 (by positivity) h_le_3767
      _ ≤ Θ ^ 4 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show Θ ^ 4 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [hS.hundred_le_theta]) h3
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have h_loc_19431 : dist_le_of_observable_family_close (exists_algebraically_closed_lift 1 (fun _ : NormalizedWeightCoordinates κ m => q) y) (sc.T ^ (1 / 1000 : ℝ)) 2 0 := by
    have := analytic_bounds_of_lift (q' := fun _ : NormalizedWeightCoordinates κ m => q) 1 y height_bound_prod
    rwa [NNReal.coe_one, mul_one] at this
  refine ⟨{
    le_mul_successive_sub := fun α j k => root_count_le_mul_difference hS.m_pos α.2 j k
    bound_eq := fun α j k => root_count_le_scale_certificate hS.hη (-(kl : ℤ)) m α.2 j k
    index_compatibility := fun α j k hk => root_count_zero_of_not_admissible hk m α.2 j
    index_eq_1 := fun α j k hk => root_count_eq_of_admissible (admissible_scale_of_small_parameters hS.hη hS.complex_coordinates hβ hk) m α.2 j
    y := exists_algebraically_closed_lift 1 (fun _ : NormalizedWeightCoordinates κ m => q) y
    rat := P₁
    exists_uniform_weight_power_bound := P₂
    abv := P₃
    upper := fun ζ₁ hG => by
      rw [div_mul_cancel₀ _ hM.ne']
      exact P₄ ζ₁ hG
    mod := h_loc_19431
    family_eq := h_loc_4636 }, rfl⟩

end ExtendedRiemannHypothesis_1.Base
