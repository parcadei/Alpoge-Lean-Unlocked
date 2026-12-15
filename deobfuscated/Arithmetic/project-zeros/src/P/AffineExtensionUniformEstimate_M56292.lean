module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ExistsSiegelUniformizationExtension_M85948
public import P.ExistsWittPrimePowerBounds_M06873
public import P.PrimePowerCoordinateLift_M48238
public import P.ExistsUniformAffineWeightBound_M63595
public import P.ResidualNegEq_M85288

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem affine_extension_uniform_estimate : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : galois_weight_type L) (b : ι → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.EncodingSizeBounds m s₀ (E.P ^ e) → E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₀ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (b z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ Y ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T))
          (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂
        E.residue_family_element b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨shifted_commutator_sandwich_eq_zero, c1, h1⟩ := LocalMeasures.exists_witt_prime_power_bounds (L := L) κ (k + 1)
  obtain ⟨mul_106, c2, h2⟩ := LocalMeasures.prime_power_coordinate_lift (L := L) κ (k + 1)
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, curve_point_vanishing_of_fiber_hypotheses, h3⟩ := LocalMeasures.exists_uniform_affine_weight_bound (L := L) κ (k + 1)
  obtain ⟨scaled_product_le_scaled_sq, integer_ring_criterion_of_saturation, h4⟩ := LocalMeasures.exists_uniform_affine_coordinate_bound (L := L) κ (k + 1)
  refine ⟨max (max shifted_commutator_sandwich_eq_zero mul_106) (max ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq), max (max c1 c2) (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation), ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr twisted_real_part_cosine_bound hs eq_zero_of_rat_mul_integral h_loc_6604 hf1 h_le_807 hfb hlo_118 hR1 hRb hS hS' hU
  have h_diff : 0 < E.Z := by linarith [E.number_field_measure_eq]
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h_loc_13445 : ∀ {j : ℕ}, j ≤ max (max shifted_commutator_sandwich_eq_zero mul_106) (max ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq) → ∀ {a : galois_weight_type L},
      E.galois_weight_bound_1 m r (E.Z ^ (max (max shifted_commutator_sandwich_eq_zero mul_106) (max ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq)))⁻¹ a → E.galois_weight_bound_1 m r (E.Z ^ j)⁻¹ a :=
    fun hj _ ha => BlowupSequenceOpenCover.galois_weight_bound_1.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos h_diff _) (pow_le_pow_right₀ map_zeta_ratio hj)) ha
  obtain ⟨H', hU'⟩ := LocalMeasures.exists_siegel_uniformization_extension (Θ := mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have e1 := h1 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr twisted_real_part_cosine_bound hs eq_zero_of_rat_mul_integral h_loc_6604 hf1 h_le_807 hfb (h_loc_13445 (by simp) hlo_118) (h_loc_13445 (by simp) hR1)
    (fun z => h_loc_13445 (by simp) (hRb z)) hS hS' hU'
  have e2 := h2 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr twisted_real_part_cosine_bound hs eq_zero_of_rat_mul_integral h_loc_6604 hf1 h_le_807 hfb (h_loc_13445 (by simp) hlo_118) (h_loc_13445 (by simp) hR1)
    (fun z => h_loc_13445 (by simp) (hRb z)) hS hS' hU'
  have spe_100 := h3 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr twisted_real_part_cosine_bound hs eq_zero_of_rat_mul_integral h_loc_6604 hf1 h_le_807 hfb (h_loc_13445 (by simp) hlo_118) (h_loc_13445 (by simp) hR1)
    (fun z => h_loc_13445 (by simp) (hRb z)) hS hS' hU'
  have finite_prime_condition_of_max_valuation_diff := h4 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr twisted_real_part_cosine_bound hs eq_zero_of_rat_mul_integral h_loc_6604 hf1 h_le_807 hfb (h_loc_13445 (by simp) hlo_118) (h_loc_13445 (by simp) hR1)
    (fun z => h_loc_13445 (by simp) (hRb z)) hS hS' hU'
  have h_lt_1098 : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h4 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff]
      linarith [E.number_field_measure_eq]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg h_diff.le _)
    nlinarith
  have t1 := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add e1 e2) spe_100)
  have t2 := (dist_triangle _ _ _).trans (add_le_add t1 finite_prime_condition_of_max_valuation_diff)
  refine t2.trans ?_
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_8

end
