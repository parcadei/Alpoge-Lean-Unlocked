module

public import P.AnalyticDirectionalEstimate_M69258
public import P.ExistsUniformRationalHeightBound_M94944
import P.ExistsUniformTraceBound_M30734

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem siegel_uniformization_swap_projection {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {a : characteristic_locus → Γ} {b : characteristic_locus → Δ}
    {c : characteristic_locus → Θ} (h : siegel_uniformization_1 fun ω => (a ω, b ω, c ω)) : siegel_uniformization_1 (exi_114 b a) := by
  let e : Γ × Δ × Θ ≃ (Δ × Γ) × Θ :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun q => (q.1.2, q.1.1, q.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : siegel_uniformization_1 (exi_114 (exi_114 b a) c) := PrimeIndexedMeasures.uniform_comp_bijective h e.bijective
  exact siegel_uniformization_1.exists_level_three_translate h2

theorem galois_weight_bound_mono {E : BlowupSequenceOpenCover L} {m r : ℕ} {δ δ' : ℝ} {a : galois_weight_type L} (h : E.galois_weight_bound_1 m r δ a) (hδ : δ ≤ δ') :
    E.galois_weight_bound_1 m r δ' a := by
  intro q q' _ _ X X' hs hs' hX hX' hp
  exact (h q q' X X' hs hs' hX hX' hp).trans hδ

theorem coordinate_pairing_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) - F.σ 0 * H F.X.V - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.tensor_parameter_relations (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := PlaceMeasure_10.ana_100 hH k
  obtain ⟨k₂, c₂, h₂⟩ := PlaceMeasure_10.exists_uniform_rational_height_bound hH k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE F hR => ?_⟩
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_mem_666 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos int_109
  have hR₁ : E.galois_weight_bound_1 F.m F.r (E.Z ^ k₁)⁻¹ (E.frame_vanishing_and_independence F.v) :=
    galois_weight_bound_mono hR (inv_anti₀ (pow_pos h_mem_666 _) (pow_le_pow_right₀ int_109 (le_max_left _ _)))
  have hR₂ : E.galois_weight_bound_1 F.m F.r (E.Z ^ k₂)⁻¹ (E.frame_vanishing_and_independence F.v) :=
    galois_weight_bound_mono hR (inv_anti₀ (pow_pos h_mem_666 _) (pow_le_pow_right₀ int_109 (le_max_right _ _)))
  have hU : siegel_uniformization_1 (exi_114 F.X.V F.X.indexed_characteristic_locus) := siegel_uniformization_swap_projection F.X.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨u', hp, h_loc_8599, hfix, h_le_267⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) hU 1
  rw [one_smul] at h_loc_8599 hfix h_le_267
  have a := h₁ E (hE.mono (le_max_left _ _)) F hR₁ u' hp h_loc_8599 hfix h_le_267
  have b := h₂ E (hE.mono (le_max_right _ _)) F hR₂ u' hp h_loc_8599 hfix h_le_267
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6

end
