import P.CutOutInWeight_M09808
import P.MulEmbeddingSumSmul_M44238

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module IntermediateField
open scoped NNReal

theorem filtered_matrix_expansion_of_valuation_norm_mean : filtered_matrix_expansion_of_valuation_norm_mean_1 := by
  intro hA L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB V V V
  have hD' := hA.degree L Ω t hB V' V' V'
  have h_loc_15228 := hT.map_aeval_eq_aeval_map_of_compatible
  have hconj := hT.conj
  have h_inj_21 : LinearIndependent Ω (j ∘ e) := IntermediateFieldValuations_3.linear_independent_semilinear_map σ j h_loc_15228 hT.ind
  have log_height_rat_cast_le_1 : ∀ N' : IterateUpperBound L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 →
      is_adapted_family N' ν e ∧ is_adapted_family N' ν' (j ∘ e) := by
    intro N' hN' hG
    have h_mem_331 : ∀ x ∈ N.1, σ x ∈ N'.1 := fun x hx => IntermediateFieldValuations_3.map_mem_normal_intermediate_field σ N'.1 (hN' hx)
    have hN : ∀ x ∈ N.1, (AlgEquiv.refl : Ω ≃ₐ[L⟮t⟯] Ω) x ∈ N'.1 := fun x hx => hN' hx
    refine ⟨fun γ b b' hbb' a => ?_, fun γ b b' hbb' a => ?_⟩
    · have h := hT.exists_bounded_rational_representation (IntermediateFieldValuations_3.upper_half_plane_linear_equiv AlgEquiv.refl N.1 N'.1 γ hN) b b' hbb' a
      simpa [IntermediateFieldValuations_3.conjugate_field_map_apply] using h
    · obtain ⟨c, hc⟩ := hM.move σ b
      obtain ⟨c', hc'⟩ := hM.move σ b'
      have hm : c.TranslatedFrame (IntermediateFieldValuations_3.upper_half_plane_linear_equiv σ N.1 N'.1 γ h_mem_331) c' := fun x => by
        rw [hc', hbb', hc, IntermediateFieldValuations_3.conjugate_field_map_apply, AlgEquiv.apply_symm_apply]
      have h1 := IntermediateFieldValuations_3.mul_embedding_sum_smul σ j h_loc_15228 a e
      have h2 := IntermediateFieldValuations_3.mul_embedding_sum_smul σ j h_loc_15228 (fun i => γ (a i)) e
      simp only [Function.comp_apply]
      rw [← h1, ← h2, hconj b' c' hc', hconj b c hc, hT.exists_bounded_rational_representation _ c c' hm]
      simp [IntermediateFieldValuations_3.conjugate_field_map_apply]
  have h_loc_3002 : ∀ b : AbsoluteValueExtensionPoint L t, PeriodPairCorrespondence b.1 (ν' b) (.span Ω (Set.range (j ∘ e))) := by
    intro b
    obtain ⟨c, hc⟩ := hM.move σ b
    obtain ⟨s, f, hf, hon⟩ := hT.valuation_group_data.1 c
    exact ⟨s, j ∘ f, IntermediateFieldValuations_3.span_comp_eq_of_span_eq σ j h_loc_15228 hf,
      IntermediateFieldValuations_3.valued_family_comp σ j h_loc_15228 hc (hconj b c hc) hon⟩
  have h_loc_23359 : is_bounded_subspace ν' (.span Ω (Set.range (j ∘ e))) := by
    refine ⟨h_loc_3002, ?_⟩
    obtain ⟨N', hN', -, hG⟩ := hM.level N ∅
    obtain ⟨-, -, -, a, ha0, ha⟩ := hD.basis ν r e hT.valuation_group_data hT.ind
    refine ⟨N', r, j ∘ e, rfl, (log_height_rat_cast_le_1 N' hN' hG).2, σ a, by simpa using ha0, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := hM.move σ b
    exact IntermediateFieldValuations_3.valued_family_comp σ j h_loc_15228 hc (hconj b c hc) (ha c (by rw [hc]; exact hb))
  refine ⟨h_inj_21, h_loc_23359, ?_, IntermediateFieldValuations_3.analytic_frame_of_independent_eval σ j h_loc_15228 e, ?_, log_height_rat_cast_le_1⟩
  · obtain ⟨hs, exists_weighted_homogeneous_monic_relation, -, -⟩ := hD.basis ν r e hT.valuation_group_data hT.ind
    obtain ⟨-, h_le_2070, -, -⟩ := hD'.basis ν' r (j ∘ e) h_loc_23359 h_inj_21
    rw [exists_weighted_homogeneous_monic_relation, h_le_2070]
    refine (hM.inv σ _ _ hs fun b b' hbb' => ?_).2
    rw [IntermediateFieldValuations_3.chart_density_comp_embedding σ j h_loc_15228 (hconj b b' hbb') e]
  · intro v wed_100 height_cons_one_le_sum
    have hs := (hD.line ν _ v hT.valuation_group_data wed_100 height_cons_one_le_sum).1
    exact (hM.inv σ _ (fun b => eta_100 (ν' b (j v))) hs fun b b' hbb' => by rw [hconj b b' hbb' v]).2

end w_arith.IntermediateFieldIndependence_2.Pair
