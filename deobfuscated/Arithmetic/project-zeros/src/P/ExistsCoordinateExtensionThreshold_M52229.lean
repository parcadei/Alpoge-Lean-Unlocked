module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.FinsuppDualCoordinateRelation_M49260
public import P.ExistsWittAffineThreshold_M44570
public import P.ExistsWeightedAffineExponents_M02751
public import P.LogCardEquivariantMapsLe_M46835
public import P.FrameReciprocalIdentity_M42937

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure

theorem exists_coordinate_extension_threshold : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → galois_weight_type L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m (b i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q i)) → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.coordinate_extension_condition X →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q X)) ≤ ∑ i, galois_weight_bound_2 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := NumberFieldMeasure_7.exists_witt_affine_threshold (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := NumberFieldMeasure_7.exists_weighted_affine_exponents (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := NumberFieldMeasure_7.exists_witt_coordinate_threshold (L := L) κ (k + 1)
  obtain ⟨c₄, h₄⟩ := NumberFieldMeasure_7.exists_witt_coordinate_exponent (L := L) κ (k + 1)
  refine ⟨k₂, max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X hι hr hb hc h_mem_1440 h_le_8100 htop blo_104
  obtain ⟨D, H, hU⟩ := NumberFieldMeasure_7.finsupp_dual_coordinate_relation E r q X blo_104
  have e₁ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc h_le_8100
    htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc h_mem_1440
    h_le_8100 htop hU
  have e₃ := h₃ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc h_le_8100
    htop hU
  have e₄ := h₄ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc h_le_8100
    htop hU
  have map_zeta_ratio : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
  have h_lt_1098 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos map_zeta_ratio k)
  have h_loc_5685 : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.number_field_measure_eq])
  have int_109 : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  linarith

end NumberFieldMeasure

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
