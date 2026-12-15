module
public import P.NonarchimedeanPlaceBound_M37235
public import P.ExistsAuxiliaryOfOrbitApproximation_M04533
public import P.NumberFieldValuationConditionValid_M24059

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_normalized_valuation
open HomogeneousCoefficientSystem

theorem projective_chart_transition {S : SmoothHomogeneousPresentation} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {W : S.G.FieldValuedPoint L}
    {b b' : Fin (S.r + 1)} {y y' : Fin (S.r + 1) → L} (hy : W.BaseChangeCompatibility y) (hy' : W.BaseChangeCompatibility y') (hb : S.ω.projective_chart_condition_1 b y)
    (hb' : S.ω.projective_chart_condition_1 b' y') :
    IntermediateField.adjoin S.E (Set.range y) = IntermediateField.adjoin S.E (Set.range y') := by
  have key : ∀ {c : Fin (S.r + 1)} {z z' : Fin (S.r + 1) → L}, W.BaseChangeCompatibility z → W.BaseChangeCompatibility z' → S.ω.projective_chart_condition_1 c z →
      IntermediateField.adjoin S.E (Set.range z) ≤ IntermediateField.adjoin S.E (Set.range z') := by
    intro c z z' hz hz' hc
    obtain ⟨u, -, hzu⟩ := hz'.exists_nonzero_smul_of_common_image hz
    have hu : u = (z' c)⁻¹ := by
      have := congrFun hzu c
      simp only [hc.2.1, Pi.smul_apply, smul_eq_mul] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    rw [hzu, Pi.smul_apply, smul_eq_mul, hu]
    exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
      (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
  exact le_antisymm (key hy hy' hb) (key hy' hy hb')

theorem add_subgroup_condition_of_stabilizer {S : SmoothHomogeneousPresentation} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] (δ : S.G.FieldValuedPoint L) {H : AddSubgroup (S.G.FieldValuedPoint S.E)} (h : S.binary_witt_polynomials δ = H) :
    add_subgroup_condition H := by
  have nonvanishing_on_closed_ball_of_frequently : ∀ p : S.G.FieldValuedPoint S.E, S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) p → p ∈ H := by
    intro p hp
    rw [← h] at hp
    have hp' : p ∈ S.binary_witt_polynomials δ := (SmoothHomogeneousPresentation.IntermediateNumberFields.point_condition_iff_specialises S δ p).1 hp
    rwa [h] at hp'
  obtain ⟨b, y, hb, hy⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous δ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1
    ((local_valuation_condition_6.trdeg_adjoin_range_le S.E y).trans_lt Cardinal.natCast_lt_aleph0)
  have hδ : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) δ := by
    rw [← h]
    exact (SmoothHomogeneousPresentation.IntermediateNumberFields.point_condition_iff_specialises S δ δ).2 fun _ _ _ h0 => h0
  refine number_field_valuation_hypothesis_2.projective_degree_base_change S H nonvanishing_on_closed_ball_of_frequently (d := d) ?_ hδ hy hb hd.ge H h
  intro L' _ _ _ _ W hW b' y' hy' hb'
  rw [← h, SmoothHomogeneousPresentation.IntermediateNumberFields.point_condition_iff_specialises] at hW
  obtain ⟨c, ξ, x, hξ, hx, h_loc_14106, hxc, hrel⟩ := hW.exists_siegel_combination_matrix S.homogeneous
  rw [← hd, projective_chart_transition hy' hx hb' hxc, projective_chart_transition hy hξ hb h_loc_14106]
  exact theta_embedding_of_point_specialization.trdeg_le_of_vanishing_implication ξ x hrel

end Corollaries_1.LogCotangent_1.has_normalized_valuation
