module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ExistsAffineErrorExponent_M28371

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_power_coordinate_lift : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : galois_weight_type L) (b : ι → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.EncodingSizeBounds m s₀ (E.P ^ e) → E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₀ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (b z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ (E.add_residue_representatives (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_residue_representatives X Y)) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
          (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := GaloisPrimeMeasure.exists_affine_error_exponent (L := L) k
  obtain ⟨c₁, h₁⟩ := GaloisPrimeMeasure.conjugate_integer_family_ne (L := L)
  refine ⟨0, max (max c₀ c₁) 1, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr twisted_real_part_cosine_bound hs eq_zero_of_rat_mul_integral h_loc_6604 hf1 h_le_807 hfb hlo_118 hR1 hRb hS hS' hU
  have hVU := GaloisPrimeMeasure.exists_residue_lift_1 E r e twisted_real_part_cosine_bound X Y H H' T hU
  have hW := GaloisPrimeMeasure.exists_uniform_residue_lift_1 E r e twisted_real_part_cosine_bound X Y H H' T hU
  have h_exists_185 := h₁ E (hE.mono (by omega)) e (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4))
    (E.add_residue_representatives X Y) hW
  have hc : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h_loc_20222 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.joint_uniformization_modulus_bound E.ℛ (a := s₀) (a' := s₁) hc
    ⟨eq_zero_of_rat_mul_integral.1, eq_zero_of_rat_mul_integral.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, eq_zero_of_rat_mul_integral.2.2.2.1⟩ ⟨hf1.1, hf1.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hf1.2.2.2.1⟩
    hs h_le_807.2.2.2.2 hf1.2.2.2.2 h_le_807.2.2.2.2 hVU hW (-1) (Or.inr rfl) h_exists_185
  have he := h₀ E (hE.mono (by omega))
  refine (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _).trans ?_
  refine (dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero, binary_sum_comm (E.ℛ.pow_100 s₁ _ _), binary_sum_comm (E.ℛ.pow_100 s₁ _ _), dist_comm]
  exact h_loc_20222.trans he

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures

end
