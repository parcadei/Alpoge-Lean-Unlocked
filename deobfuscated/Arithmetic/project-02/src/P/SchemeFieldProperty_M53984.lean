import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

theorem scheme_field_property : field_embedding_property := by
  intro formHeight_1 h_loc_16887 h_arg_9613 h_arg_10890 h_arg_14038 h_arg_8532 F _ _ C
  obtain ⟨hff, h_loc_17562, -, -⟩ := h_arg_8532 F C
  obtain ⟨hfd, hH⟩ := (formHeight_1 F C.field).2 hff
  refine ⟨h_loc_17562 ▸ hfd, ?_, fun U V hUV => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := hff.1
    obtain ⟨G⟩ := h_arg_10890 F C.field φ hφ.ne_zero
    obtain ⟨C', -, -, ⟨e⟩, U', V', hU', hV', hcov⟩ := h_arg_14038 F C.field φ G hff hφ
    obtain ⟨i, -⟩ := (h_arg_9613 F C C').2 ⟨e.symm⟩
    open AlgebraicGeometry in
    refine ⟨i.hom ⁻¹ᵁ U', i.hom ⁻¹ᵁ V', hU'.preimage_of_isIso i.hom,
      hV'.preimage_of_isIso i.hom, ?_⟩
    open AlgebraicGeometry in
    rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
  · obtain ⟨A, B, hAB, hA, hB, hAB'⟩ := h_loc_16887 F C U V hUV
    obtain ⟨h1, h2⟩ := hH A B hAB
    unfold curve_open_pair_data
    rw [hA, hB, hAB']
    refine ⟨h1, ?_⟩
    rw [h2, prime_matrix_condition_of_siegel_geometry, h_loc_17562]

end w_arith.SmoothCurve_1
