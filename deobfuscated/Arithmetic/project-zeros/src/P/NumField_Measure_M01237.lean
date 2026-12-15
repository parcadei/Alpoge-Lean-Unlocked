module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.AffineExtensionUniformEstimate_M56292
public import P.AffineExtensionComplexityBound_M12663

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem star : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : galois_weight_type L) (b : ι → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.EncodingSizeBounds m s₀ (E.P ^ e) → E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₀ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (b z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      let β := E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂
        E.residue_family_element b (fun _ => E.P ^ e) T
      dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ Y ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
          (E.S.dist_le_of_rare_residue_error β) ≤ (E.Z ^ k)⁻¹ ∧
        |matrix_family_bilinear_form (E.S.ControlledFiberMap X) (E.S.dist_le_of_rare_residue_error β) - galois_weight_bound_2 m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := AdelicMeasure_8.affine_extension_uniform_estimate (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := AdelicMeasure_8.affine_extension_complexity_bound (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr twisted_real_part_cosine_bound hs f₁ f₂ f₃ f₄ fb r₀ r₁ norm_leading_coeff_mul_le h_arg_5869 h_arg_3071 hU
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hδ : ∀ k₀, k₀ ≤ max k₁ k₂ → (E.Z ^ max k₁ k₂)⁻¹ ≤ (E.Z ^ k₀)⁻¹ := fun k₀ hk =>
    inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos int_109) _) (pow_le_pow_right₀ int_109 hk)
  have hR : ∀ (a : galois_weight_type L) (k₀ : ℕ), k₀ ≤ max k₁ k₂ → E.galois_weight_bound_1 m r (E.Z ^ max k₁ k₂)⁻¹ a →
      E.galois_weight_bound_1 m r (E.Z ^ k₀)⁻¹ a := fun a k₀ hk h => galois_weight_bound_1.mono le_rfl le_rfl (hδ k₀ hk) h
  have hk₁ : k₁ ≤ max k₁ k₂ := le_max_left _ _
  have hk₂ : k₂ ≤ max k₁ k₂ := le_max_right _ _
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) m r e s₀ s₁ b X Y H T hι hr twisted_real_part_cosine_bound hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₁ r₀) (hR _ _ hk₁ r₁) (fun z => hR _ _ hk₁ (norm_leading_coeff_mul_le z)) h_arg_5869 h_arg_3071 hU,
    h₂ E (hE.mono (le_max_right _ _)) m r e s₀ s₁ b X Y H T hι hr twisted_real_part_cosine_bound hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₂ r₀) (hR _ _ hk₂ r₁) (fun z => hR _ _ hk₂ (norm_leading_coeff_mul_le z)) h_arg_5869 h_arg_3071 hU⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
