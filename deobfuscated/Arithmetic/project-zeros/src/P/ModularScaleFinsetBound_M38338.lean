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

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

theorem modular_scale_finset_bound (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      cartier_image_condition (exists_algebraically_closed_lift 1 (fun _ : NormalizedWeightCoordinates κ m => q) y) (R' + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨4, 280, ?_⟩⟩
  intro C c hC hc B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS W q q₁ _ _ _ h_loc_14161 hqW h_loc_4636 hq₁ y R' D o U δ e₁ Λ e h_ne_zero_650 hD0
    h_loc_17854 ho h_loc_24773 hδ he₁ he hΛ hle_115 dedekind_valuation double_le_scaled_pow log_height_rat_cast_le_1 orbit_height h_loc_18341 height_linear_forms_le
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hS.exists_small_power_specialization.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h_le_889 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have integral_base_eq : (4 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_889
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) integral_base_eq
  have h_le_4474 : (10 : ℝ) ^ (50 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_1837 : Θ ^ 5 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) hS.finite_family_condition_35
  have h_le_4227 : 100 * Θ ^ 4 ≤ sc.T := by
    have h' : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
      rw [show Θ ^ 5 = Θ * Θ ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg h_le_3767 4)
    linarith
  have h_loc_23734 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by norm_num)) h_le_1837
  have hσ1 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ h_le_5806
  have hme_102 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ pol_110 hk
  have hh : sc.T ^ c ≤ h := hS.exists_normal_closure_valuations.scale_pow_le_2
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) hh
  have matrix_submodule_eq : sc.T ^ 6 ≤ h := le_trans (hme_102 6 (by omega)) hh
  have h_le_6254 : Real.log (h * sc.T) ≤ Θ := hS.linear_relation
  have h_le_8496 : (h * sc.T) ^ c ≤ sc.ω.Λ := hS.exists_normal_closure_valuations.bound_trans_eq
  set H := h * sc.T with h_arg_11003
  have h_loc_14443 : sc.T ≤ H := by rw [h_arg_11003]; exact le_mul_of_one_le_left adj_101.le h_le_3732
  have hle_101 : (1 : ℝ) ≤ H := le_trans pol_110 h_loc_14443
  have h_ne_zero_173 : 0 < H := by linarith
  have h_loc_22941 : (10 : ℝ) ^ 9 ≤ H := le_trans h_le_889 h_loc_14443
  have h_loc_6813 : (10 : ℝ) ≤ H := le_trans (by norm_num) h_loc_22941
  have hr : SeparatedScaleBounds (H ^ 2) sc.T (1 / sc.T) :=
    { bound_refl := le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_left₀ (by norm_num) h_loc_6813 2)
      power_lower_bound := h_le_889
      scale_condition_eq := le_trans h_loc_14443 (le_self_pow₀ hle_101 (by norm_num))
      log_identity := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right matrix_submodule_eq (by positivity)
          _ ≤ h ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_3732 (by norm_num)) (by positivity)
          _ = H ^ 2 := by rw [h_arg_11003]; ring
      inv_scale_le := le_rfl
      inv_le_one_1 := by rw [div_le_one adj_101]; exact pol_110
      exists_bounded_degree_coefficients := ⟨sc.ω, by
        calc (H ^ 2) ^ 140 = H ^ 280 := by ring
          _ ≤ H ^ c := pow_le_pow_right₀ hle_101 (by omega)
          _ ≤ sc.ω.Λ := h_le_8496⟩ }
  have hcard : (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) = κ * (m + 1) := by
    simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]
  have h_le_5243 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have height_bound_prod : Real.log (∏ _α : NormalizedWeightCoordinates κ m, (N : ℝ)) ≤ (Θ ^ 2) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have h_loc_6687 : (κ : ℝ) ≤ Θ := hS.local_log_condition
    have h_loc_10017 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.log_eq]
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.period_index_le_exp h_le_5243 (mul_nonneg h_le_3767 (by linarith))
          exact mul_le_mul h_loc_6687 h_loc_10017 (by positivity) h_le_3767
      _ ≤ (Θ ^ 2) ^ 2 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show (Θ ^ 2) ^ 2 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_le_3767 3)
  set s := sc.T ^ (1 / 2 : ℝ) with h_arg_579
  have hs0 : 0 ≤ s := Real.rpow_nonneg adj_101.le _
  have hss : s * s = sc.T := by rw [h_arg_579, ← Real.rpow_add adj_101]; norm_num
  have det_eq_weight_two_minor : 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have : s * s < 2 * 2 := mul_self_lt_mul_self hs0 hlt
    linarith
  have h_loc_23778 : s ≤ sc.T / 2 := by
    have : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right det_eq_weight_two_minor hs0
    linarith
  have h_le_6538 : R' ≤ s := by linarith
  have h_loc_3903 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log adj_101 h_loc_14443) h_le_6254
  have h_loc_6797 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have hK : 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ Θ ^ 4 := by
    rw [NNReal.coe_one, one_div, div_inv_eq_mul, Real.log_mul (pow_pos (by linarith) 2).ne' adj_101.ne',
      Real.log_pow]
    have hA : 1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T) ≤ 4 * Θ := by push_cast; linarith
    have hQ : 100 * Θ ^ 3 ≤ Θ ^ 4 := by
      calc 100 * Θ ^ 3 = Θ ^ 3 * 100 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left hΘ (pow_nonneg h_le_3767 3)
        _ = Θ ^ 4 := by ring
    have h_loc_21996 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ h_le_5806
    calc 20 * 1 * Θ ^ 2 * (1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T)) + 2
        ≤ 20 * 1 * Θ ^ 2 * (4 * Θ) + 2 := by gcongr
      _ = 80 * Θ ^ 3 + 2 := by ring
      _ ≤ Θ ^ 4 := by linarith
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ sc.T := by rw [NNReal.coe_one]; exact pol_110
  have hRT : R' ≤ sc.T := by linarith
  have hR'' : R' + 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ sc.T := by
    linarith
  have hD' : D ≤ H ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc D * 10 ^ 9 ≤ D * H := mul_le_mul_of_nonneg_left h_loc_22941 hD0
      _ ≤ H * H := mul_le_mul_of_nonneg_right h_loc_17854 h_ne_zero_173.le
      _ = H ^ 2 := by ring
  have key := single_modulus_family_bound hr 1 hρ (fun _ : NormalizedWeightCoordinates κ m => q) hσ1 h_loc_23734 height_bound_prod hRT hR'' hD' log_height_rat_cast_le_1
  refine cartier_image_condition_mono key ?_ ?_ ?_
  ·
    have : Θ ^ 4 ≤ Θ ^ C := pow_le_pow_right₀ h_le_5806 (by omega)
    linarith
  ·
    rw [Real.log_pow]
    have h_le_2473 : 4 * Θ ≤ sc.T := by
      calc 4 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) h_le_3767
        _ = Θ ^ 2 := by ring
        _ ≤ sc.T := h_loc_23734
    have h_le_1057 : sc.T ^ 7 ≤ sc.T ^ c := hme_102 7 (by omega)
    have abv_100 : 0 ≤ sc.T ^ 6 := by positivity
    have h' : 2 * sc.T ^ 6 * (((2 : ℕ) : ℝ) * Real.log H) ≤ sc.T ^ 7 := by
      push_cast
      calc 2 * sc.T ^ 6 * (2 * Real.log H) = sc.T ^ 6 * (4 * Real.log H) := by ring
        _ ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left (by linarith) abv_100
        _ = sc.T ^ 7 := by ring
    linarith
  ·
    have hlo_156 : (10 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
      calc (10 : ℝ) = ((10 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) h_le_4474 (by norm_num)
    have h_le_2983 : (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
      calc (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) = 5 * sc.T ^ (-1 : ℝ) := by
            rw [NNReal.coe_one, Real.rpow_neg_one]
            ring
        _ ≤ sc.T ^ (1 / 50 : ℝ) * sc.T ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg adj_101.le _)
        _ = sc.T ^ (-(49 / 50 : ℝ)) := by
            rw [← Real.rpow_add adj_101]
            norm_num
    linarith

end ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility
