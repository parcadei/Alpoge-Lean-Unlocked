import P.FinitePlaceMatrixBound_M47764

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

theorem matrix_hypothesis_holds : matrix_specialization_bound := by
  intro h_loc_7730 h_arg_5375 F ι _ _ _ _ n M Φ G w o hG hinj dif_105 hint hbound
  obtain ⟨τ, hτ, -, h_loc_4613⟩ := h_loc_7730 F ι n M Φ w hinj dif_105 hint
  have h_inj_35 := h_arg_5375 F n ((Φ w * M).submatrix τ id) w G (hG.trans h_loc_4613) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := h_inj_35

end w_arith.FixedDegree_1
