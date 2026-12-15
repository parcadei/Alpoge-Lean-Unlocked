module

public import P.NumField_Measure_M01237
public import P.ExistsSiegelUniformizationExtension_M85948

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniformization_reorder_quadruple {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] {X : characteristic_locus → A}
    {Y : characteristic_locus → B} {T : characteristic_locus → C} {H : characteristic_locus → D} (h : siegel_uniformization_1 fun ω => ((X ω, Y ω, T ω), H ω)) :
    siegel_uniformization_1 fun ω => (X ω, Y ω, H ω, T ω) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h
    { toFun := fun p => (p.1.1, p.1.2.1, p.2, p.1.2.2)
      invFun := fun p => ((p.1, p.2.1, p.2.2.2), p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem bilinear_approximation_bound {V : Type*} [MetricSpace V] [MetricCone V] [Had_100 V] (A B F : V) (M δ N : ℝ)
    (hd : dist A B ≤ δ) (hm : |matrix_family_bilinear_form F B - M| ≤ δ) (hN : isi_100 F ≤ N) : matrix_family_bilinear_form A F ≤ M + δ + N * δ := by
  have h1 := abs_le.1 (MetricCone.pairing_sub_profile_bound F A B)
  have h2 := abs_le.1 hm
  have h3 : isi_100 F * dist A B ≤ N * δ := mul_le_mul hN hd dist_nonneg ((MetricCone.matrix_norm_nonneg F).trans hN)
  rw [MetricCone.matrix_family_pairing_comm A F]
  linarith [h1.2, h2.2]

theorem characteristic_family_estimate : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (s₀ s₁ : galois_weight_type L) (b : ν → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (T : ν → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.EncodingSizeBounds m s₀ (E.P ^ e) → E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₀ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (b z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => (X ω, Y ω, fun z => T z ω)) → isi_100 (E.S.ControlledFiberMap X) ^ 2 ≤ E.Z ^ (2 * κ + 8) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives X Y) ⊞₂ E.ℛ.pow_100 s₀ _ Y ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) (E.S.ControlledFiberMap X) ≤
        galois_weight_bound_2 m s₀ + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := star (L := L) κ (k + κ + 5)
  refine ⟨k₁, c₁, ?_⟩
  intro E hE ν _ _ m r e s₀ s₁ b X Y T hν hr twisted_real_part_cosine_bound hs f₁ f₂ f₃ f₄ fb r₀ r₁ norm_leading_coeff_mul_le h_arg_5869 h_arg_3071 hU hF
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := LocalMeasures.exists_siegel_uniformization_extension (Θ := mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  obtain ⟨hd, hm⟩ := h₁ E hE m r e s₀ s₁ b X Y H T hν hr twisted_real_part_cosine_bound hs f₁ f₂ f₃ f₄ fb r₀ r₁ norm_leading_coeff_mul_le h_arg_5869 h_arg_3071
    (uniformization_reorder_quadruple hH)
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hW : (1 : ℝ) ≤ E.Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have hN : isi_100 (E.S.ControlledFiberMap X) ≤ E.Z ^ (κ + 4) := by
    have h2 : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
    rw [h2] at hF
    nlinarith [MetricCone.matrix_norm_nonneg (E.S.ControlledFiberMap X)]
  have key := bilinear_approximation_bound _ _ _ _ _ _ hd hm hN
  have hz : 0 < E.Z ^ k := by positivity
  have h_diff : 0 < E.Z := by linarith
  have hk₁ : E.Z ^ (k + κ + 5) = E.Z ^ k * (E.Z ^ (κ + 4) * E.Z) := by ring
  have matrix_field_condition : 1 + E.Z ^ (κ + 4) ≤ E.Z ^ (κ + 4) * E.Z := by nlinarith
  have h_loc_18716 : (1 + E.Z ^ (κ + 4)) * (E.Z ^ (k + κ + 5))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [hk₁]
    calc (1 + E.Z ^ (κ + 4)) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹
        ≤ (E.Z ^ (κ + 4) * E.Z) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹ :=
          mul_le_mul_of_nonneg_right matrix_field_condition (by positivity)
      _ = (E.Z ^ k)⁻¹ := by
          have h0 : E.Z ^ (κ + 4) * E.Z ≠ 0 := by positivity
          field_simp
  linarith [key, h_loc_18716]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_2

end
