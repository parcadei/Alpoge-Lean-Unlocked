module

public import P.ExistsUniformRootCertificateExponent_M95884
public import P.InvariantFamilyExtension_M19419
public import P.DivisibleModuliScaleEstimate_M35778
public import P.SiegelUniformizationFstOfProd_M67785
public import P.AnalyticMatrixBoundsMono_M00916
public import P.IndepCoordRestrict_M21759
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SeparatedScaleBounds_M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_root_enumeration_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {K P' P : σ → RootEnumerationCertificate} {q q₂ q₃ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ BasePointFreeForms S₁ hle_112 ScaleDominates s : ℝ} (θ : ℝ≥0) (u : Inv_100 w (∀ α, ZMod (q α))),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).AffineRelationSystem m k₀ k₁) → (∀ α, (P' α).AffineRelationSystem m k₀ k₁) → (∀ α, (P α).AffineRelationSystem m k₀ k₁) → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ ScaleDominates → ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α) ≤ ScaleDominates ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 40 * Real.log sc.T ≤ U) →
    zc ≤ lo → lo + ((c : ℝ) + 60) * Real.log sc.T ≤ U →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, q₃ α ∣ q₂ α) → (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₂ α) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 20 * Real.log sc.T) →
    cartier_image_condition u R D o → prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η K) u lo U δ →
    (∀ X : characteristic_locus → ∀ α, ZMod (q α), siegel_uniformization_1 X → isi_100 ((global_bound_of_projective_image θ u).Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, ResidueCellEstimate w sc (q₂ α) (root_window_weight h η P' α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 u (Inv_100.wei_100 fun α => (ζ α).toInv_100) (δ' * Real.sqrt (Fintype.card σ))) →
    dist_le_of_observable_family_close u S Λ e₀ →
    SeparatedScaleBounds BasePointFreeForms S₁ hle_112 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * (θ + 1) * s * (1 + Real.log (s / hle_112)) + 3 ≤ S₁ → D + S₁ ^ 6 * Real.log BasePointFreeForms ≤ BasePointFreeForms / 10 ^ 9 →
    ∃ st : RationalBoxApproximation w sc h η P q'' (D + 3 * S₁ ^ 6 * Real.log BasePointFreeForms) (R + 20 * (θ + 1) * s * (1 + Real.log (s / hle_112)) + 3)
        (o + (2 * θ + 8) * hle_112)
        (Real.sqrt (ultrascale_error_term sc (∑ α, profile_comparison sc.n (root_window_weight h η P α) (root_window_weight h η P α)) (Fintype.card σ) ScaleDominates
          (δ + 3 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) (δ' + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) e₀ Λ S / Fintype.card σ)),
      st.y = exists_algebraically_closed_lift 1 q'' (global_bound_of_projective_image θ u) ∧
        prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
  obtain ⟨valuation_det_le_of_span, hcb⟩ := exists_uniform_root_certificate_exponent
  obtain ⟨cc, hcc⟩ := prime_power_residue_family_condition.divisible_moduli_scale_estimate
  obtain ⟨coeff_add_2, hca⟩ := prime_power_residue_family_condition.exists_uniform_modulus_threshold
  refine ⟨max (max valuation_det_le_of_span cc) coeff_add_2, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ K P' P q q₂ q₃ q'' Q _ _ _ _ _ R D o δ δ' S Λ e₀ BasePointFreeForms S₁ hle_112 ScaleDominates s θ u
    hT he hsup h_loc_19076 h_arg_4101 h_loc_8850 hθ hKP h_arg_7491 hσ h_le_6909 h_le_2509 h_loc_3952 hU hq h_loc_6987 h_le_2395 h_arg_8619 h_arg_12173 h_arg_3625 h_arg_3285 h_arg_9268 h_arg_10117
    h_loc_1783 hQ log_height_rat_cast_le_1 h_loc_18341 h_loc_6445 hle orbit_height h_loc_2028 hs1 hsS h_loc_3603 hRS h_mem_2232
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_7910 : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ pol_110
  have h_loc_9421 : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun hab => pow_le_pow_right₀ pol_110 hab
  have hcast : ∀ {x y : ℝ} (n : ℕ), 0 ≤ x → x * sc.T ^ n ≤ y → x ≤ y :=
    fun n hx hxy => le_trans (le_mul_of_one_le_right hx (h_loc_7910 n)) hxy
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h_loc_10249 : ∀ α, (q₃ α : ℝ) ≤ q₂ α := fun α => hcast _ (Nat.cast_nonneg _) (h_arg_3285 α)
  have h_le_5399 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have h1 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (h_arg_12173 α)
    have h2 := Real.log_le_log (hpos (q₂ α)) h1
    linarith [hq α]
  have h_loc_18072 : ∀ α, Real.log (q₃ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q₃ α)) (h_loc_10249 α)).trans (h_le_5399 α)
  have h_le_7720 : ∀ α, zc ≤ Real.log (q₂ α) := fun α =>
    (h_arg_9268 α).trans (Real.log_le_log (hpos (q₃ α)) (h_loc_10249 α))
  have h_le_7199 : ∀ α, Real.log (Q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [(hQ α).2]
  have h_loc_2990 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_le_7199 α).trans hU
  have h_loc_11932 : ∀ α, (q₂ α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (hcast 4 (Nat.cast_nonneg _) (h_arg_12173 α)) (pow_nonneg adj_101.le _)) (h_loc_1783 α)
  have h_loc_16761 : ∀ α, (q₃ α : ℝ) * sc.T ^ cc ≤ q₂ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (h_loc_9421 ((le_max_right valuation_det_le_of_span cc).trans (le_max_left _ _))) (Nat.cast_nonneg _)) (h_arg_3285 α)
  have h_loc_24873 : ∀ X : σ → RootEnumerationCertificate, (∀ α, (X α).AffineRelationSystem m k₀ k₁) → ∀ α, (scale_root_certificates_1 θ X α).AffineRelationSystem m k₀ k₁ := by
    intro X hX α
    have h_loc_2816 := hX α
    simp only [RootEnumerationCertificate.AffineRelationSystem] at h_loc_2816 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h_loc_2816
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      simp only [scale_root_certificates_1]
      exact min_le_min_right _ (h1 k hij)
    · intro j k
      simp only [scale_root_certificates_1]
      exact (min_le_left _ _).trans (h2 j k)
    · intro j k hj
      simp only [scale_root_certificates_1, h3 j k hj]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
    · intro j k eva_108
      apply h4 j k
      intro h0
      apply eva_108
      simp only [scale_root_certificates_1, h0]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  have h_loc_7743 := h_loc_24873 P' h_arg_4101
  have h_loc_11748 : ∀ α, (fun j μ => root_window_weight h η K α j μ - θ) = root_window_weight h η P α := by
    intro α; funext j μ
    simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals]
    split_ifs
    · exact hKP α j _
    · exact zero_tsub θ
  have h_loc_6464 : ∀ α, (fun j μ => root_window_weight h η P' α j μ - θ) = root_window_weight h η P α := by
    intro α; funext j μ
    simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals]
    split_ifs
    · exact h_arg_7491 α j _
    · exact zero_tsub θ
  have h_loc_12237 : ∀ (X : σ → RootEnumerationCertificate) α, root_window_weight h η (scale_root_certificates_1 θ X) α = fun j μ => min (root_window_weight h η X α j μ) θ := by
    intro X α; funext j μ
    simp only [root_window_weight, RootEnumerationCertificate.concatenate_intervals, scale_root_certificates_1]
    split_ifs
    · rfl
    · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm
  have h_loc_8606 := h_loc_12237 P'
  have h_loc_20433 : ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (root_window_weight h η P' α)) := fun α =>
    (hsup _ (h_arg_4101 α)).1 (Q α) (hQ α).1 (h_le_7199 α)
  have h_loc_17827 : ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (fun j μ => min (root_window_weight h η P' α j μ) θ)) := fun α => by
    rw [← h_loc_8606 α]; exact (hsup _ (h_loc_7743 α)).1 (Q α) (hQ α).1 (h_le_7199 α)
  have h_loc_15303 : ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (fun j μ => root_window_weight h η P' α j μ - θ)) := fun α => by
    rw [h_loc_6464 α]; exact (hsup _ (h_loc_8850 α)).1 (Q α) (hQ α).1 (h_le_7199 α)
  have h_loc_22277 : ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ResidueCellEstimate w sc n (fun j μ => min (root_window_weight h η P' α j μ) θ), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro α n _ h1 h2
    rw [← h_loc_8606 α]
    exact (hsup _ (h_loc_7743 α)).2 n h1 h2
  have hex' : ∀ α, ∃ ζ : ResidueCellEstimate w sc (q₂ α) (root_window_weight h η P' α), prime_power_residue_family_condition.ResidueMomentBounds ζ := fun α =>
    (hsup _ (h_arg_4101 α)).2 (q₂ α) (h_le_7720 α) (h_le_5399 α)
  choose ζ' hζ' using hex'
  have h_ne_zero_336 : 0 < prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_pos_of_pos adj_101 _
  have h_loc_24654 : Real.sqrt (∑ _α : σ, prime_power_residue_family_condition.neg_mul_error_bound sc 4 ^ 2) = prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_ne_zero_336.le, mul_comm]
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have h_loc_24864 : ∀ X : σ → RootEnumerationCertificate, (∀ α, (X α).AffineRelationSystem m k₀ k₁) →
      ∀ α, RootEnumerationCertificate.AffineRelationSystem (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) m k₀ k₁ := by
    intro X hX α
    have h_loc_2816 := hX α
    simp only [RootEnumerationCertificate.AffineRelationSystem] at h_loc_2816 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h_loc_2816
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
    · intro j k
      have hp := h2 j k
      have hm : min (X α j k) θ ≤ 1 := (min_le_left _ _).trans hp
      calc (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
        _ = 1 := by norm_num
    · intro j k hj
      simp [h3 j k hj, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
    · intro j k eva_108
      apply h4 j k
      intro h0
      apply eva_108
      simp [h0, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have h_loc_19786 : ∀ (X : σ → RootEnumerationCertificate) α, RootEnumerationCertificate.concatenate_intervals (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (root_window_weight h η X α + fun j μ => min (root_window_weight h η X α j μ) θ) := by
    intro X α; funext j μ
    simp only [RootEnumerationCertificate.concatenate_intervals, root_window_weight, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp [min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have h_loc_10539 := h_loc_24864 P' h_arg_4101
  have h_loc_1808 := h_loc_19786 P'
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q' α) (root_window_weight h η K α)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) (fun m μ => min (root_window_weight h η K α m μ) θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α) (fun m μ => root_window_weight h η K α m μ - θ)) ∧
        Nonempty (w.InvariantPairApproximation sc (Q' α)
          ((1 / 2 : ℝ≥0) • (root_window_weight h η K α + fun m μ => min (root_window_weight h η K α m μ) θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hsup _ (h_loc_19076 α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_⟩
    · rw [← h_loc_12237 K α]; exact (hsup _ (h_loc_24873 K h_loc_19076 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [h_loc_11748 α]; exact (hsup _ (h_loc_8850 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← h_loc_19786 K α]; exact (hsup _ (h_loc_24864 K h_loc_19076 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
  have h_loc_13626 : ∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ResidueCellEstimate w sc q' (fun m μ => min (root_window_weight h η K α m μ) θ), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro q' _ h1 h2 α
    rw [← h_loc_12237 K α]
    exact (hsup _ (h_loc_24873 K h_loc_19076 α)).2 q' (h_loc_6987.trans h1) h2
  have h_loc_9757 : lo + ((coeff_add_2 : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc : (coeff_add_2 : ℝ) ≤ ((max (max valuation_det_le_of_span cc) coeff_add_2 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have := mul_le_mul_of_nonneg_right hc h_loc_3903
    linarith
  have h_loc_2960 : ((coeff_add_2 : ℝ) + 30) * Real.log sc.T ≤ U := by
    obtain ⟨α⟩ := (inferInstance : Nonempty σ)
    have hc : (coeff_add_2 : ℝ) ≤ ((max (max valuation_det_le_of_span cc) coeff_add_2 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h1 : sc.T ^ (max (max valuation_det_le_of_span cc) coeff_add_2) ≤ (q₂ α : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg adj_101.le _)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q₃ α)))) (h_arg_3285 α)
    have h2 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (h_arg_12173 α)
    have h3 : Real.log (sc.T ^ (max (max valuation_det_le_of_span cc) coeff_add_2)) ≤ Real.log (q α) :=
      Real.log_le_log (pow_pos adj_101 _) (h1.trans h2)
    rw [Real.log_pow] at h3
    have := mul_le_mul_of_nonneg_right hc h_loc_3903
    linarith [hq α]
  have h_loc_23319 := hca (p := root_window_weight h η K) hT hσ hU hθ h_loc_9757 h_loc_2960 u hex h_loc_13626 h_loc_18341
  have h_loc_10983 : (fun α j μ => root_window_weight h η K α j μ - θ) = root_window_weight h η P := by
    funext α; exact h_loc_11748 α
  have h_loc_11446 : prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) (global_bound_of_projective_image θ u) lo (U - 10 * Real.log sc.T) (δ + 3 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) :=
    h_loc_10983 ▸ h_loc_23319
  have h_loc_15634 : ∀ α (h_arg_11793 : ResidueCellEstimate w sc (q₂ α) (root_window_weight h η P α)), prime_power_residue_family_condition.ResidueMomentBounds h_arg_11793 →
      SquareCornerBounds (global_bound_of_projective_image θ (ζ' α).toInv_100) h_arg_11793.toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
    intro α
    set N : ℕ := ⌈sc.T ^ 10⌉₊ with hN
    have hN1 : sc.T ^ 10 ≤ (N : ℝ) := Nat.le_ceil _
    have hN2 : (N : ℝ) ≤ 2 * sc.T ^ 10 := by
      have := Nat.ceil_lt_add_one (pow_nonneg adj_101.le 10 : (0 : ℝ) ≤ sc.T ^ 10)
      linarith [h_loc_7910 10]
    have h_le_1119 : 0 < N := Nat.ceil_pos.mpr (pow_pos adj_101 10)
    haveI : NeZero (Q α * N) := ⟨Nat.mul_ne_zero (NeZero.ne _) h_le_1119.ne'⟩
    have h_ne_zero_368 := hpos (Q α)
    have h_lt_359 : (0 : ℝ) < N := by exact_mod_cast h_le_1119
    have h_loc_21591 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * N : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hN1 h_ne_zero_368.le
    have h_le_5243 : Real.log (N : ℝ) ≤ Real.log 2 + 10 * Real.log sc.T := by
      calc Real.log (N : ℝ) ≤ Real.log (2 * sc.T ^ 10) := Real.log_le_log h_lt_359 hN2
        _ = Real.log 2 + 10 * Real.log sc.T := by
          rw [Real.log_mul (by norm_num) (pow_pos adj_101 10).ne', Real.log_pow]; push_cast; ring
    have h_le_5513 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) polynomial_relation_iff
    have h_loc_22132 : Real.log ((Q α * N : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
      rw [Nat.cast_mul, Real.log_mul h_ne_zero_368.ne' h_lt_359.ne']
      linarith [(hQ α).2]
    have h_le_6860 : lo ≤ Real.log ((Q α * N : ℕ) : ℝ) := by
      have h_loc_9122 : (1 : ℝ) ≤ N := by exact_mod_cast h_le_1119
      rw [Nat.cast_mul, Real.log_mul h_ne_zero_368.ne' h_lt_359.ne']
      linarith [(hQ α).1, Real.log_nonneg h_loc_9122]
    have h_loc_20544 : Nonempty (w.InvariantPairApproximation sc (Q α * N) (root_window_weight h η P' α)) :=
      (hsup _ (h_arg_4101 α)).1 (Q α * N) h_le_6860 h_loc_22132
    have h_loc_20327 : Nonempty (w.InvariantPairApproximation sc (Q α * N) (fun j μ => min (root_window_weight h η P' α j μ) θ)) := by
      rw [← h_loc_8606 α]; exact (hsup _ (h_loc_7743 α)).1 (Q α * N) h_le_6860 h_loc_22132
    have hfH : Nonempty (w.InvariantPairApproximation sc (Q α)
        ((1 / 2 : ℝ≥0) • (root_window_weight h η P' α + fun j μ => min (root_window_weight h η P' α j μ) θ))) := by
      rw [← h_loc_1808 α]; exact (hsup _ (h_loc_10539 α)).1 (Q α) (hQ α).1 (h_le_7199 α)
    have h_mem_1800 : ∃ h_loc_1150 : ResidueCellEstimate w sc (q₂ α)
        ((1 / 2 : ℝ≥0) • (root_window_weight h η P' α + fun j μ => min (root_window_weight h η P' α j μ) θ)), prime_power_residue_family_condition.ResidueMomentBounds h_loc_1150 := by
      rw [← h_loc_1808 α]; exact (hsup _ (h_loc_10539 α)).2 (q₂ α) (h_le_7720 α) (h_le_5399 α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => root_window_weight h η P' α j μ - θ) = b →
        ∀ h_arg_11793 : ResidueCellEstimate w sc (q₂ α) b, prime_power_residue_family_condition.ResidueMomentBounds h_arg_11793 → SquareCornerBounds (global_bound_of_projective_image θ (ζ' α).toInv_100) h_arg_11793.toInv_100 (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
      intro b hb h_arg_11793 h_loc_11328
      subst hb
      obtain ⟨h_loc_3898, h_mem_1387⟩ := h_loc_22277 α (q₂ α) (h_le_7720 α) (h_le_5399 α)
      exact hcc (w := w) (sc := sc) (q := q₂ α) (q' := q₃ α) (Q := Q α) (a := root_window_weight h η P' α) (θ := θ)
        hT hθ (h_arg_3625 α) (h_loc_16761 α) (h_loc_11932 α) (h_loc_2990 α) (h_loc_20433 α) (h_loc_17827 α) (h_loc_15303 α)
        (h_loc_22277 α (q₃ α) (h_arg_9268 α) (h_loc_18072 α)) (Q₂ := Q α * N) h_loc_21591 (h_loc_22132.trans hU) h_loc_20544 h_loc_20327 hfH h_mem_1800
        (hζ' α) h_mem_1387 h_loc_11328
    exact key _ (h_loc_6464 α)
  have h_loc_6164 : ∀ ζ : ∀ α, ResidueCellEstimate w sc (q₂ α) (root_window_weight h η P α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 (global_bound_of_projective_image θ u) (Inv_100.wei_100 fun α => (ζ α).toInv_100)
        ((δ' + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) * Real.sqrt (Fintype.card σ)) := by
    intro ζ hζ
    have h1 := projective_image_relation (hle ζ' hζ') θ
    have h_loc_19040 : SquareCornerBounds (global_bound_of_projective_image θ (Inv_100.wei_100 fun α => (ζ' α).toInv_100)) (Inv_100.wei_100 fun α => (ζ α).toInv_100)
        (prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Real.sqrt (Fintype.card σ)) := by
      intro X hX
      rw [projective_image_product_apply θ (fun α => (ζ' α).toInv_100) X hX, ← h_loc_24654]
      exact (SquareCornerBounds.wei_100 (e := fun _ => prime_power_residue_family_condition.neg_mul_error_bound sc 4) fun α => h_loc_15634 α (ζ α) (hζ α)) X hX
    refine family_le_mono (le_of_square_corner_bounds h1 h_loc_19040) ?_
    have h0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Real.sqrt (Fintype.card σ) := mul_nonneg h_ne_zero_336.le (Real.sqrt_nonneg _)
    have e : (δ' + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) * Real.sqrt (Fintype.card σ) =
        δ' * Real.sqrt (Fintype.card σ) + 4 * (prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Real.sqrt (Fintype.card σ)) := by ring
    rw [e]
    linarith
  have h_le_8225 : 0 < hle_112 := lt_of_lt_of_le (one_div_pos.mpr (by linarith [h_loc_2028.power_lower_bound])) h_loc_2028.inv_scale_le
  have h_lt_325 : 0 ≤ 1 + Real.log (s / hle_112) := by
    have h1 : 1 ≤ s / hle_112 := (one_le_div h_le_8225).mpr (le_trans h_loc_2028.inv_le_one_1 hs1)
    have := Real.log_nonneg h1
    linarith
  have h_le_5931 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
  have hp1 : 0 ≤ (θ : ℝ) * s * (1 + Real.log (s / hle_112)) := mul_nonneg (mul_nonneg h_ne_zero_1249 (by linarith)) h_lt_325
  have hp2 : 0 ≤ s * (1 + Real.log (s / hle_112)) := mul_nonneg (by linarith) h_lt_325
  have projection_relations_vanish : 20 * ((θ : ℝ) + 1) * s * (1 + Real.log (s / hle_112)) =
      20 * ((θ : ℝ) * s * (1 + Real.log (s / hle_112))) + 20 * (s * (1 + Real.log (s / hle_112))) := by ring
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * s * (1 + Real.log (s / hle_112)) + 1 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / hle_112)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / hle_112))) := by ring
    linarith
  have h_loc_15499 : 0 ≤ S₁ ^ 6 * Real.log BasePointFreeForms :=
    mul_nonneg (pow_nonneg (by linarith [h_loc_2028.power_lower_bound]) _) (Real.log_nonneg (by linarith [h_loc_2028.bound_refl]))
  have hD : D ≤ BasePointFreeForms / 10 ^ 9 := by linarith
  have hH : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ s ^ 2 := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    exact h_loc_3603
  have h_loc_1848 := invariant_family_error_bound h_loc_2028 θ (h_le_5931.trans (by linarith)) hs1 hsS hH hR hR' hD log_height_rat_cast_le_1
  have h_loc_19195 : sc.e ≤ (sc.T ^ valuation_det_le_of_span)⁻¹ := le_trans he (inv_anti₀ (pow_pos adj_101 _) (h_loc_9421 ((le_max_left valuation_det_le_of_span cc).trans (le_max_left _ _))))
  have hRb : R + 20 * θ * s * (1 + Real.log (s / hle_112)) + 1 + 20 * s * (1 + Real.log (s / hle_112)) + 2 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / hle_112)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / hle_112))) := by ring
    have spe_100 : 20 * s * (1 + Real.log (s / hle_112)) = 20 * (s * (1 + Real.log (s / hle_112))) := by ring
    linarith
  have h_loc_2411 : finite_ball_condition w sc h η m k₀ k₁ lo (U - 10 * Real.log sc.T + 30 * Real.log sc.T) zc := by
    intro X hX
    exact ⟨fun Q' _ h1 h2 => (hsup X hX).1 Q' h1 (by linarith), fun q' _ h1 h2 => (hsup X hX).2 q' h1 (by linarith)⟩
  have h_mem_1589 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hqb : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U - 10 * Real.log sc.T := fun α => by
    linarith [hq α]
  have hQb : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
    fun α => ⟨(hQ α).1, by linarith [(hQ α).2]⟩
  obtain ⟨st, h_arg_12847, h_arg_8396⟩ := hcb (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (P := P) (q := q) (q₂ := q₂) (q'' := q'') (Q := Q)
    (R := R + 20 * θ * s * (1 + Real.log (s / hle_112)) + 1) (D := D + S₁ ^ 6 * Real.log BasePointFreeForms)
    (o := o + (2 * θ + 3) * hle_112) (δ := δ + 3 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) (δ' := δ' + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) (S := S) (Λ := Λ)
    (e₀ := e₀) (BasePointFreeForms := BasePointFreeForms) (S₁ := S₁) (hle_112 := hle_112) (ScaleDominates := ScaleDominates) (s := s)
    (global_bound_of_projective_image θ u) hT h_loc_19195 h_loc_2411 h_loc_8850 hσ h_le_6909 h_le_2509 h_loc_3952 h_mem_1589 hqb h_arg_8619 h_arg_12173 h_arg_10117 h_loc_1783 hQb h_loc_1848 h_loc_11446 h_loc_6445 h_loc_6164
    (analytic_bounds_projection θ orbit_height) h_loc_2028 hs1 hsS h_loc_3603 hRb h_mem_2232
  have h_le_4922 : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_5605 : prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
    intro Q' _ h1 h2 J
    have h2' : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
      fun α => ⟨(h2 α).1, by linarith [(h2 α).2]⟩
    exact family_le_mono (h_arg_8396 Q' h1 h2' J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨{ ζ := st.ζ, good := st.good, y := st.y, rat := ?_, mab_100 := st.mab_100 }, h_arg_12847, h_loc_5605⟩
  have hr := st.rat
  convert hr using 1 <;> ring

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
