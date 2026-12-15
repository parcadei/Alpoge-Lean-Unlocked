module

public import P.PadicCoefficientPrecompEquiv_M65327
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M63204
public import P.SquareCornerBoundsMap_M16091
public import P.InverseScaleErrorBounds_M05341
public import P.ExistsUniformPairApproximationBound_M60352
public import P.ExistsResidueMomentBounds_M96931
public import P.ModularScaleEstimate_M87931
public import P.ExistsRootResidueThreshold_M21209

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {σ : Type}

def combine_split_residues {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def translate_right_residues {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

theorem multi_modulus_scale_estimate : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → RootEnumerationCertificate} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ BasePointFreeForms S₁ hle_112 s : ℝ} (θ : ℝ≥0) (u : Inv_100 w (∀ α, ZMod (q α))),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).AffineRelationSystem m k₀ k₁) → (∀ α, (P' α).AffineRelationSystem m k₀ k₁) → (∀ α, (P α).AffineRelationSystem m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.InvariantPairApproximation sc (q α) (root_window_weight h η K α),
      SquareCornerBounds u (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    cartier_image_condition u R D o → prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η K) u lo U δ →
    (∀ ζ : ∀ α, ResidueCellEstimate w sc (q₁ α) (root_window_weight h η P' α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 u (Inv_100.wei_100 fun α => (ζ α).toInv_100) (δ₁ * Real.sqrt (Fintype.card σ))) →
    dist_le_of_observable_family_close u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    SeparatedScaleBounds BasePointFreeForms S₁ hle_112 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / hle_112)) + 20 ≤ S₁ → D ≤ BasePointFreeForms / 10 ^ 9 →
    ∃ st : RationalBoxApproximation w sc h η (Sum.elim (scale_root_certificates_1 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log BasePointFreeForms)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / hle_112)) + 20) (o + (20 + 4 * θ) * hle_112) (ε + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc),
      st.y = prime_power_residue_family_condition.invariant_siegel_sum θ qx u ∧
      (∀ (PolynomialSubstitution_20 : σ → ℕ) [∀ i, NeZero (PolynomialSubstitution_20 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ PolynomialSubstitution_20 i) →
        (∀ i, lo ≤ Real.log (PolynomialSubstitution_20 i) ∧ Real.log (PolynomialSubstitution_20 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.InvariantPairApproximation sc (PolynomialSubstitution_20 i) (root_window_weight h η P i),
          Le combine_split_residues (Inv_100.wei_100 fun i => (J i).toEquivariantApproximation.toInv_100) st.y
            ((δ + prime_power_residue_family_condition.neg_mul_error_bound sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) ∧
      (∀ h_arg_11155 : ∀ i, ResidueCellEstimate w sc (q₃ i) (root_window_weight h η P i), (∀ i, prime_power_residue_family_condition.ResidueMomentBounds (h_arg_11155 i)) →
        Le translate_right_residues st.y (Inv_100.wei_100 fun i => (h_arg_11155 i).toInv_100)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * int_to_lex_product ((sc.T ^ 9)⁻¹) S +
              prime_power_residue_family_condition.neg_mul_error_bound sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * int_to_lex_product (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨c₁, h₁⟩ := ResidueClasses.exists_root_modulus_threshold
  obtain ⟨c₂, h₂⟩ := ResidueClasses.exists_root_comparison_threshold
  obtain ⟨c₃, h₃⟩ := ResidueClasses.exists_root_residue_threshold
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ BasePointFreeForms S₁ hle_112 s θ u
    h_loc_23662 h_le_3658 h_le_8362 h_arg_907 h_arg_10143 h_arg_6857 h_arg_11865 h_arg_7144 h_arg_11899 h_le_4510 h_loc_24500 h_le_229 h_loc_2812 h_le_5031 h_arg_1892 h_le_1773 h_le_6579 h_le_2519 h_le_6604 h_le_2335 h_le_428 h_arg_10319 h_loc_21724 h_le_31 h_loc_1811 evr_100 h_arg_8390 h_loc_4197 h_arg_5121 h_arg_7150 h_arg_1852 iteration_bound_ge_aux a32 h_arg_2095 h_arg_12605 h_arg_410 h_arg_12018 blm_100 h_arg_3986
  obtain ⟨st, hst⟩ := h₁ (max c₁ (max c₂ c₃)) (le_max_left _ _) θ u h_loc_23662 h_le_3658 h_le_8362 h_arg_907 h_arg_10143 h_arg_6857 h_arg_11865 h_arg_7144 h_arg_11899 h_le_4510 h_loc_24500 h_le_229 h_loc_2812 h_le_5031 h_arg_1892 h_le_1773 h_le_6579 h_le_2519 h_le_6604 h_le_2335 h_le_428 h_arg_10319 h_loc_21724 h_le_31 h_loc_1811 evr_100 h_arg_8390 h_loc_4197 h_arg_5121 h_arg_7150 h_arg_1852 iteration_bound_ge_aux a32 h_arg_2095 h_arg_12605 h_arg_410 h_arg_12018 blm_100 h_arg_3986
  refine ⟨st, hst, ?_, ?_⟩
  · rw [hst]
    exact h₂ (max c₁ (max c₂ c₃)) ((le_max_left _ _).trans (le_max_right _ _)) θ u h_loc_23662 h_le_3658 h_le_8362 h_arg_907 h_arg_10143 h_arg_6857 h_arg_11865 h_arg_7144 h_arg_11899 h_le_4510 h_loc_24500 h_le_229 h_loc_2812 h_le_5031 h_arg_1892 h_le_1773 h_le_6579 h_le_2519 h_le_6604 h_le_2335 h_le_428 h_arg_10319 h_loc_21724 h_le_31 h_loc_1811 h_arg_8390 h_loc_4197 h_arg_5121 h_arg_7150 h_arg_1852 iteration_bound_ge_aux a32 h_arg_2095 h_arg_12605 h_arg_410 h_arg_12018 h_arg_3986
  · rw [hst]
    exact h₃ (max c₁ (max c₂ c₃)) ((le_max_right _ _).trans (le_max_right _ _)) θ u h_loc_23662 h_le_3658 h_le_8362 h_arg_907 h_arg_10143 h_arg_6857 h_arg_11865 h_arg_7144 h_arg_11899 h_le_4510 h_loc_24500 h_le_229 h_loc_2812 h_le_5031 h_arg_1892 h_le_1773 h_le_6579 h_le_2519 h_le_6604 h_le_2335 h_le_428 h_arg_10319 h_loc_21724 h_le_31 h_loc_1811 h_arg_8390 h_loc_4197 h_arg_5121 h_arg_7150 h_arg_1852 iteration_bound_ge_aux a32 h_arg_2095 h_arg_12605 h_arg_410 h_arg_12018 h_arg_3986

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
