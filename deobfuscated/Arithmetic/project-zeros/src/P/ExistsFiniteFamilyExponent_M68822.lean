module
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.ExistsUniformFiniteFamilyBound_M20548
public import P.LogarithmicScaleBounds_M35918
public import P.FinitePairingOfResidueMeasure_M22450
public import P.OneLeUltrascaleHeight_M53192
public import P.ResidueFamilySupport_M78391
public import P.RootScaleBoundsEstimate_M35155
public import P.ExistsRefinedAffineRelation_M64490
public import P.NonemptyOfUniformBox_M40270
public import P.AffineRelationRootEnumeration_M84537
public import P.WtNonneg_M99748
public import P.ExistsConfigurationExponent_M81728
public import P.OneLeUltrascaleHeight_M07607
public import P.ExpIntegerScaleMulLeTwo_M79288
public import P.UltrascalePowerBoundsMono_M20950

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.PrimeWeightCounts

open Classical

set_option maxHeartbeats 800000 in
theorem exists_finite_family_exponent (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce →
    ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∃ c : ℕ,
    ∀ (c' : ℕ) (ChainMatrixConditions A₁ β B x η : ℝ) (n m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale)
      (h E ρ o ε U δ : ℝ),
    c ≤ c' → FiniteEntropy_1.UltrascalePowerBounds ce c' B x sc h → sc.n = n → 0 < β → β ≤ 1 / 500 → NumberFieldApproximationData η f → integer_family_growth_condition cp m η f →
    (∀ ℓ k, f ℓ k ≤ m) → e₀ ≤ side → 0 ≤ E → 0 ≤ ε → 0 ≤ δ → 0 ≤ o →
    LogarithmicScaleBounds C ChainMatrixConditions A A₁ cp c x η n m ⌊cp * m / 2⌋₊ (Fintype.card Λ) side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
      ⌊Real.log (x ^ (-A₁)) / η⌋ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 sc.T h sc.Y E ρ o ε U δ →
    measure_parameter_bounds w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : RootScaleBounds w sc h η β ⌊cp * m / 2⌋₊ (indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'')) (2 ^ eq₂) (2 ^ e₃)
        (root_enumeration_of_index f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * indexed_family_weight η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
          ChainMatrixConditions * h * Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (ChainMatrixConditions * ⌊cp * m / 2⌋₊ * Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (3 * sc.n * Real.log sc.Y) (U / 2) (ChainMatrixConditions * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''), ResidueCellEstimate w sc (2 ^ eq₂) ((root_enumeration_of_index f α).concatenate_intervals h η),
        (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) ∧
        SquareCornerBounds S.y (Inv_100.wei_100 fun α => (ζ α).toInv_100)
          ((ChainMatrixConditions * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')))) := by
  obtain ⟨h_arg_12463, hK⟩ := exists_configuration_exponent hH
  obtain ⟨h_arg_14243, hU⟩ := finite_pairing_of_residue_measure hH hT
  obtain ⟨h_arg_10857, hS⟩ := exists_scale_constants hH
  obtain ⟨h_arg_10018, hM⟩ := exists_uniform_scale_constant hH
  refine ⟨max (max h_arg_12463 h_arg_14243) (max h_arg_10857 h_arg_10018), fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK⟩ := hK ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce) cp hcp
  obtain ⟨C₂, hC₂, hU⟩ := hU ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨C₃, h_loc_13037, hS⟩ := hS ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨C₄, h_loc_13704, hM⟩ := hM ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _)), fun A hA => ?_⟩
  obtain ⟨c₁, hK⟩ := hK (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c₂, hU⟩ := hU (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_left _ _)) A hA
  obtain ⟨c₃, hS⟩ := hS (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨c₄, hM⟩ := hM (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro c' ChainMatrixConditions A₁ β B x η n m Λ _ _ _ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 w sc h E ρ o ε U δ
    hc' h_loc_24702 hn hβ h_le_1699 h_loc_17340 h_arg_224 hfm he₀ hE hε hδ ho hN h_lt_879
  subst hn
  have integral_finset : (1 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  have analytic_geometry : (0 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := by linarith
  have hx1 : 1 ≤ x := hN.one_le_x
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := hN.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := hN.scale_pow_le_2
  have hlt_103 : 0 < η := hN.log_scale_bounds_2.coeff_gap_sub_one
  have h_le_3447 : η ≤ 1 / 10000 := hN.log_scale_bounds_2.error_le_inv_two_pow
  have h_loc_4601 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_loc_6340 : (0 : ℝ) ≤ (max (max c₁ c₂) (max c₃ c₄) : ℕ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_loc_4601
  have hlo_101 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := Real.rpow_nonneg adj_101 _
  have h_loc_19055 : FiniteEntropy_1.UltrascalePowerBounds ce (max (max c₁ c₂) (max c₃ c₄)) B x sc h := ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx1 hc' h_loc_24702
  have hr1 : 1 ≤ ⌊cp * m / 2⌋₊ := hN.half_le_radius
  have hrm : ⌊cp * m / 2⌋₊ < m := hN.succ_rank_le_scale
  have hmn : m ≤ sc.n := hN.nat_abs_le_level_bound
  have h_loc_18474 : residue_family_bound η m (fun α : indexed_configuration m ⌊cp * m / 2⌋₊ Λ => induced_integer_profile f α) := induced_profile_family_bound h_arg_224 hfm
  have h_iff_23 : m ≤ ((Fin.last m : Fin (m + 1)) : ℕ) + ⌊cp * m / 2⌋₊ := by simp
  haveI h_loc_1715 : Nonempty (indexed_configuration m ⌊cp * m / 2⌋₊ Λ) := ⟨⟨(Classical.arbitrary Λ, Fin.last m), h_iff_23⟩⟩
  have hN₀ : 1 ≤ N₀ := hN.initial_index_pos
  have h_loc_18931 : Nonempty (indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) := by
    obtain ⟨k⟩ := h_loc_1715
    exact ⟨(k, ⟨0, hN₀⟩)⟩
  obtain ⟨S₁⟩ := hK (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_left _ _)) h_arg_10458 B x w sc h η
    sc.n m ⌊cp * m / 2⌋₊ Λ f e₀ side N₀ κ E ρ o ε U δ h_loc_19055 hx1 rfl
    (ultrascale_bounds_mono hN.log_scale_bounds_2 rfl le_rfl (by simp [Fintype.card_prod]))
    (by have := hN.clog; have : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _; linarith)
    hN.valuation_condition_mul_right hrm hmn h_loc_17340 hfm hN.eight_le_level hN.period_index_le_exp he₀ hN.side_log_le_bound hN.volume_le_two_pow_side hN.eta_le_side_log_inv_cube hE hN.transform_relation_coeffs hN.total_degree_le hε hN.epsilon_le_one_div_hundred
    ho hN.valuation_le_one_of_integral_model hδ hN.hundred_le_u_of_scale_separation hN.root_submonoid_le h_lt_879
  have h_loc_20799 : Fintype.card ((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [Fintype.card_prod, Fintype.card_prod, card_indexed_configuration m _ Λ hrm, Fintype.card_fin, Fintype.card_fin]
  have h_le_2458 : (Fintype.card ((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [h_loc_20799]; push_cast; ring
  have hX₁ : 0 ≤ X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε := by
    unfold X₁
    have h1 : 0 ≤ ε * (sc.n : ℝ) * ((side : ℝ) * Real.log 2) ^ 2 := by
      have := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) sc.n); positivity
    exact mul_nonneg (mul_nonneg analytic_geometry (by positivity)) (by nlinarith [sq_nonneg (sc.n : ℝ)])
  have h_loc_743 := sum_root_weights_bound (fun α : (indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α.1.1))
    (fun α j k => refined_approximation_le_one _ j k) hlt_103 h_le_3447 m
  have h_le_3775 : 0 ≤ ∑ α : (indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ, RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (induced_integer_profile f α.1.1)) η m 0 (integer_scale η) :=
    Finset.sum_nonneg fun α _ => wt_nonneg _ hlt_103.le _ _ _
  have h_loc_22292 : (1 : ℝ) ≤ h_arg_10458 := by linarith [hN.log_scale_bounds_2.ge]
  have h_loc_15795 : (1 : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := le_trans (one_le_pow₀ h_loc_22292) hN.eight_le_level
  have h_loc_2606 : residue_family_bound η m (fun α : (indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => induced_integer_profile f α.1.1) := by
    unfold residue_family_bound at h_loc_18474 ⊢
    exact ⟨fun α k => h_loc_18474.1 α.1.1 k, fun α k => h_loc_18474.2 α.1.1 k⟩
  have h_loc_9103 : (0 : ℝ) ≤ side * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) exc_100
  obtain ⟨S₂⟩ := hU (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_left _ _)) h_arg_14000 B x w sc h η m ⌊cp * m / 2⌋₊ (indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) κ
    (fun α => induced_integer_profile f α.1.1) (x ^ (-A₁)) side eq' e₁ _ _ _ _ _ _ (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)
    h_loc_19055 hx1 (ultrascale_bounds_mono hN.logarithmic_scale_bounds rfl le_rfl h_loc_20799.le) hN.clog hN.constant_le_scale hr1 hrm.le (by exact_mod_cast hmn)
    h_loc_2606 h_loc_18931 (Real.rpow_pos_of_pos (by linarith) _) hN.rpow_neg_le_tenth hN.inv_rpow_le_scale hN.kappa_eq_ceil_inv_sq
    hN.side_eq hN.weighted_dyadic_le_two_pow_side hN.side_log_le_scale hN.volume_le_two_pow_eq_prime hN.product_le_two_pow hN.ratio_pow_le_two_pow_first hN.size_le_two_pow_first
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h_loc_22292 analytic_geometry) h_loc_15795) hN.R₁
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_le_3775) h_loc_9103)
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hX₁))
    (by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_743 (by linarith : (0 : ℝ) ≤ h)) h_loc_9103
      have h2 := hN.D₁
      rw [h_le_2458] at h1 ⊢
      linarith)
    hX₁ le_rfl
    (by unfold log_scale_bound; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg adj_101 _))
    hN.error_le_neg_three_fifths (add_nonneg (mul_nonneg analytic_geometry hε) hlo_101) hN.mul_epsilon_add_error_le_one (add_nonneg (mul_nonneg analytic_geometry hδ) hlo_101) hN.rpow_le_side_remainder
    (by linarith [hN.root_submonoid_le]) S₁
  have h_le_1358 : 0 ≤ log_scale_bound N₀ κ sc.T o := by
    unfold log_scale_bound; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg adj_101 _)
  have hκ : 0 < κ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, Nat.cast_zero] at h_loc_15795; linarith
  have h_ne_zero_434 : Nonempty ((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) := by
    obtain ⟨g⟩ := h_loc_18931
    exact ⟨(g, ⟨0, hκ⟩)⟩
  have h_loc_17802 : (0 : ℝ) ≤ h_arg_14000 := by linarith [hN.logarithmic_scale_bounds.ge]
  have h_loc_5333 : Fintype.card (((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, h_loc_20799, Fintype.card_fin]
  have h_le_1152 : (Fintype.card (((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [h_loc_5333]; push_cast; ring
  have h_loc_9746 := sum_root_weights_bound (fun α : ((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1) => root_enumeration_certificate_of_multiplicities ⌊cp * m / 2⌋₊ (induced_integer_profile f α.1.1.1) α.2)
    (fun α j k => (affine_relation_root_enumeration hr1 (h_loc_18474.1 α.1.1.1) (residue_family_support_bounds hlt_103 h_loc_18474 α.1.1.1) α.2).2.1 j k) hlt_103 h_le_3447 m
  have h_le_1479 : 0 ≤ ∑ α : ((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1),
      RootEnumerationCertificate.wt (root_enumeration_certificate_of_multiplicities ⌊cp * m / 2⌋₊ (induced_integer_profile f α.1.1.1) α.2) η m 0 (integer_scale η) :=
    Finset.sum_nonneg fun α _ => wt_nonneg _ hlt_103.le _ _ _
  have h_loc_22134 : 0 ≤ log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) := by unfold log_growth_profile; exact mul_nonneg analytic_geometry (by positivity)
  have heq : (0 : ℝ) ≤ eq' * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) exc_100
  have h_le_1542 : (0 : ℝ) ≤ (max (max C₁ C₂) (max C₃ C₄)) * sc.n := mul_nonneg analytic_geometry (Nat.cast_nonneg _)
  obtain ⟨S₃⟩ := hS (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_right _ _)) h_arg_2544 B x w sc h η m ⌊cp * m / 2⌋₊ ((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ)
    (fun α => induced_integer_profile f α.1.1) N' eq' e₁ e₁' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε))
    h_loc_19055 hx1 (ultrascale_bounds_mono hN.logarithmic_scale_bounds_2 rfl le_rfl h_loc_5333.le) hN.clog hN.mul_log_le_rpow_div hr1 (by exact_mod_cast hmn)
    (by exact_mod_cast hrm.le.trans hmn) h_loc_2606 h_ne_zero_434 hN.initial_index_nonpos hN.exp_neg_le_primary_scale hN.pow_le_index_1 hN.N'_le
    hN.first_pow_mul_le_eq_prime hN.secondary_pow_mul_le_eq_prime hN.refined_pow_mul_le_first hN.refined_pow_mul_le_secondary hN.third_pow_mul_le_refined hN.volume_le_two_pow_third hN.eq_prime_le_secondary_add_dim hN.eq_prime_log_le_primary_scale hN.eta_le_eq_log_inv_cube
    (Real.one_le_rpow (by linarith [hN.logarithmic_scale_bounds.ge]) analytic_geometry) hN.R₂
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_le_1479) heq)
      (mul_nonneg (mul_nonneg (mul_nonneg analytic_geometry (by linarith)) (Nat.cast_nonneg _)) (add_nonneg hX₁ (by positivity))))
    (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hN.D₂
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_9746 (by linarith : (0 : ℝ) ≤ h)) heq
      rw [h_le_1152] at h1 ⊢
      unfold log_growth_profile
      linarith)
    h_loc_22134 (le_of_eq (by unfold log_growth_profile; ring))
    (add_nonneg (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) h_le_1358) (Real.rpow_nonneg adj_101 _)) hN.error_le_half_decay
    (add_nonneg (add_nonneg (mul_nonneg analytic_geometry (add_nonneg (mul_nonneg analytic_geometry hε) hlo_101))
      (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) h_le_1358)) (Real.rpow_nonneg h_loc_17802 _)) hN.weighted_degree_le_total_degree_mul hN.weighted_error_le_dim_sq
    (add_nonneg (add_nonneg (mul_nonneg analytic_geometry (add_nonneg (mul_nonneg analytic_geometry hδ) hlo_101))
      (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) h_le_1358)) (Real.rpow_nonneg h_loc_17802 _))
    (by linarith [hN.rpow_le_dim_remainder]) (by linarith [hN.root_submonoid_le])
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) h_le_1358)) hlo_101)
    (div_nonneg analytic_geometry adj_101) (by norm_num) (by linarith [hN.large_rpow]) S₂
  have h_loc_5552 : (1 : ℝ) ≤ h_arg_2544 := by linarith [hN.logarithmic_scale_bounds_2.ge]
  have h_loc_11316 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow h_loc_5552 (by positivity)) hN.pow_le_index_1
  have h_loc_17238 : 0 < N' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at h_loc_11316; linarith
  have h_loc_18196 : Nonempty (((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') := by
    obtain ⟨g⟩ := h_ne_zero_434
    exact ⟨(g, ⟨0, h_loc_17238⟩)⟩
  have h_loc_6069 : Fintype.card ((((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, h_loc_20799, Fintype.card_fin, Fintype.card_fin]
  have h_loc_16641 : (Fintype.card ((((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [h_loc_6069]; push_cast; ring
  have h_loc_5342 := sum_root_weights_bound (fun α : (((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1) =>
      root_certificate_sub_const (root_enumeration_certificate_of_multiplicities ⌊cp * m / 2⌋₊ (induced_integer_profile f α.1.1.1.1) α.2) (1 / 2))
    (fun α j k => le_trans tsub_le_self
      ((affine_relation_root_enumeration hr1 (h_loc_18474.1 α.1.1.1.1) (residue_family_support_bounds hlt_103 h_loc_18474 α.1.1.1.1) α.2).2.1 j k)) hlt_103 h_le_3447 m
  have h_le_7913 : 0 ≤ ∑ α : (((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
      RootEnumerationCertificate.wt (root_certificate_sub_const (root_enumeration_certificate_of_multiplicities ⌊cp * m / 2⌋₊ (induced_integer_profile f α.1.1.1.1) α.2) (1 / 2)) η m 0 (integer_scale η) :=
    Finset.sum_nonneg fun α _ => wt_nonneg _ hlt_103.le _ _ _
  have h_loc_23059 : 0 ≤ log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    unfold log_growth_profile at h_loc_22134 ⊢; exact mul_nonneg analytic_geometry (add_nonneg h_loc_22134 (by positivity))
  have h_loc_13984 : (0 : ℝ) ≤ eq₂ * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) exc_100
  have h_loc_13613 : residue_family_bound η m (fun α : (((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') => induced_integer_profile f α.1.1.1) := by
    unfold residue_family_bound at h_loc_18474 ⊢
    exact ⟨fun α k => h_loc_18474.1 α.1.1.1 k, fun α k => h_loc_18474.2 α.1.1.1 k⟩
  have matrix_geometry_eq : h * (∑ α : (((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
        RootEnumerationCertificate.wt (root_certificate_sub_const (root_enumeration_certificate_of_multiplicities ⌊cp * m / 2⌋₊ (induced_integer_profile f α.1.1.1.1) α.2) (1 / 2)) η m 0 (integer_scale η)) * (eq₂ * Real.log 2) +
      (max (max C₁ C₂) (max C₃ C₄)) * h * Fintype.card ((((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) * (log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) ≤
      h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * m * (eq₂ * Real.log 2) +
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_5342 (by linarith : (0 : ℝ) ≤ h)) h_loc_13984
    rw [h_loc_16641] at h1 ⊢
    have h2 : (max (max C₁ C₂) (max C₃ C₄)) * h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) *
        (log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) =
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
      conv_rhs => rw [log_growth_profile]
      ring
    linarith
  obtain ⟨S₄, ζ, hζ, h_loc_19040⟩ := hM (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_right _ _)) h_arg_11184 B x w sc h η β m ⌊cp * m / 2⌋₊
    (((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') (fun α => induced_integer_profile f α.1.1.1) N'' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (log_growth_profile (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)))
    h_loc_19055 hx1 (ultrascale_bounds_mono hN.rescaled_log_bounds rfl le_rfl h_loc_6069.le) hN.clog hβ h_le_1699 hr1 hrm.le (by exact_mod_cast hmn)
    h_loc_13613 (fun α k hk => induced_profile_exponential_bound hcp hlt_103 h_le_3447 hβ h_le_1699 h_arg_224 α.1.1.1 k hk) h_loc_18196 hN.initial_index_nonpos hN.exp_neg_le_secondary_scale
    hN.third_pow_mul_le_secondary hN.size_le_two_pow_third hN.secondary_log_le_scale
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h_loc_5552 analytic_geometry) h_loc_11316) hN.R₃
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_le_7913) h_loc_13984)
      (mul_nonneg (mul_nonneg (mul_nonneg analytic_geometry (by linarith)) (Nat.cast_nonneg _)) (add_nonneg h_loc_22134 (by positivity))))
    (le_trans matrix_geometry_eq hN.D₃) h_loc_23059 (le_of_eq (by unfold log_growth_profile; ring))
    hN.combined_scale_sq_le_count hN.count_le_time
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [matrix_geometry_eq]) (by norm_num))
      (Nat.cast_nonneg _)) hN.weighted_count_bound)
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) h_le_1358) (Real.rpow_nonneg adj_101 _)) (mul_nonneg (by norm_num) (Real.rpow_nonneg adj_101 _))))
    hN.count_error_le_decay (mul_nonneg analytic_geometry (add_nonneg (add_nonneg (add_nonneg (mul_nonneg analytic_geometry (add_nonneg (mul_nonneg analytic_geometry hε) hlo_101)) (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) h_le_1358)) (Real.rpow_nonneg h_loc_17802 _)) hlo_101)) hN.log_error_le_one (mul_nonneg analytic_geometry (add_nonneg (add_nonneg (add_nonneg (mul_nonneg analytic_geometry (add_nonneg (mul_nonneg analytic_geometry hδ) hlo_101)) (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) h_le_1358)) (Real.rpow_nonneg h_loc_17802 _)) hlo_101))
    (by linarith [hN.log_margin_le]) (by linarith [hN.root_submonoid_le])
    (mul_nonneg analytic_geometry (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) (Real.sqrt_nonneg _)) (mul_nonneg (mul_nonneg analytic_geometry (by positivity)) h_le_1358)) hlo_101) (div_nonneg analytic_geometry adj_101)) hlo_101))
    (mul_nonneg (mul_nonneg analytic_geometry (Nat.cast_nonneg _)) (div_nonneg analytic_geometry adj_101))
    (mul_nonneg (mul_nonneg analytic_geometry (Nat.cast_nonneg _)) (by positivity)) hN.scaled_count_le_rpow S₃
  let upper_half_plane_twist : Fin (N₀ * κ * N' * N'') ≃ ((Fin N₀ × Fin κ) × Fin N') × Fin N'' :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _))
  let e' : indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'') ≃ (((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'' :=
    (Equiv.prodCongr (Equiv.refl _) upper_half_plane_twist).trans ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))) (Equiv.refl _)))
  let component_mul_projection_apply : finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'') ≃ ((((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1) := Equiv.prodCongr e' (Equiv.refl _)
  have h_le_1834 : (Fintype.card (((((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := by rw [Fintype.card_congr component_mul_projection_apply]
  have h_loc_3779 : (∑ α : ((((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1),
      RootEnumerationCertificate.wt (root_enumeration ⌊cp * m / 2⌋₊ (induced_integer_profile f α.1.1.1.1.1) α.2) η ⌊cp * m / 2⌋₊ 0 ⌈Real.log 1.9 / η⌉) =
      indexed_family_weight η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f := by
    unfold indexed_family_weight
    exact (Fintype.sum_equiv component_mul_projection_apply _ _ fun α => rfl).symm
  have hc0 : (0 : ℝ) ≤ Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (⌊cp * m / 2⌋₊ : ℝ) + 1 := by positivity
  letI : DecidableEq ((((indexed_configuration m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') := instDecidableEqProd
  obtain ⟨I', hI'⟩ := root_certificate_modulus_transfer e' S₄
  obtain ⟨I'', h_ne_zero_1233⟩ := root_scale_bounds_estimate I'
    (D' := h * indexed_family_weight η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
      ChainMatrixConditions * h * Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + sc.n ^ 2))
    (U' := U / 2)
    (R' := x * Real.sqrt (Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (ν' := Real.sqrt (ChainMatrixConditions * ⌊cp * m / 2⌋₊ * Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (by
      rw [h_loc_3779, h_le_1834]
      have := mul_le_mul_of_nonneg_left hN.iterated_bound_le_energy
        (mul_nonneg (by linarith : (0 : ℝ) ≤ h) hc0)
      linarith)
    (by
      rw [h_le_1834, Real.sqrt_mul hr0]
      have := mul_le_mul_of_nonneg_right hN.sqrt_mul_log_le (Real.sqrt_nonneg (Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))
      linarith)
    hN.scaled_error_le_neg_pow
    (by
      rw [h_le_1834, show (max (max C₁ C₂) (max C₃ C₄)) * Real.sqrt ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ)) =
        Real.sqrt ((max (max C₁ C₂) (max C₃ C₄)) ^ 2 * ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (finite_family_index m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq analytic_geometry]]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right hN.sq_mul_succ_le_linear hc0
      linarith)
    (by linarith [hN.half_le_remainder]) hN.delta_error_bound hN.total_error_le_rpow hN.weighted_count_le_rpow hN.count_error_le_inv_sqrt
  refine ⟨I'', fun α => ζ (e' α.1, α.2), fun α => hζ _, ?_⟩
  rw [h_ne_zero_1233]
  have h_le_4618 := hI' ζ _ h_loc_19040
  refine fun X hX => (h_le_4618 X hX).trans ?_
  rw [h_le_1834]
  exact mul_le_mul_of_nonneg_right hN.epsilon_error_bound (Real.sqrt_nonneg _)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights
