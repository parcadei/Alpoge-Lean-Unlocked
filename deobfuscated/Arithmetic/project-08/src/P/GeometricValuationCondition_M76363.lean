import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

theorem geometric_valuation_condition_9 : field_coordinate_condition_1 := open CategoryTheory AlgebraicGeometry in by
  intro h_loc_9872 submodule_integrality h_loc_19222 coordinate_polynomial_5 h_loc_17268 h_arg_9613 h_arg_10890 h_loc_7162 h_loc_23403 analytic_polynomial_condition_13 h_arg_8532 F _ _ C w O hO
  have : IsDiscreteValuationRing O := (h_loc_9872 F C.field w O ∅ C.prime_matrix_condition_of_siegel_geometry hO).1.1
  have hgen : rational_bivariate_degree_condition F C.field C.prime_matrix_condition_of_siegel_geometry := (h_arg_8532 F C).2.2.1
  constructor
  · rintro ⟨𝒳, t, i, hs, hp, hpb⟩
    obtain ⟨-, hint, e, he⟩ := coordinate_polynomial_5 F C O 𝒳 t i hs hpb
    have := hint
    have := hp
    have : SmoothOfRelativeDimension 1 t := h_loc_17268 F C O 𝒳 t i hs hpb
    obtain ⟨𝒜, h𝒜⟩ := h_loc_19222 O C.field 𝒳 t e (fun a => by rw [he a]; rfl)
    exact (h_loc_9872 F C.field w O 𝒜 C.prime_matrix_condition_of_siegel_geometry hO).2 h𝒜 hgen
  · intro hw
    obtain ⟨φ, hφ, eval2_smul_of_is_homogeneous⟩ := submodule_integrality F C.field w O C.prime_matrix_condition_of_siegel_geometry hO hgen hw
    have h_le_170 : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
    obtain ⟨G⟩ := h_arg_10890 O C.field φ h_le_170
    obtain ⟨h_loc_758, hsmooth⟩ := h_loc_7162 O C.field φ G h_le_170
    obtain ⟨G', i', h_loc_25035⟩ := h_loc_23403 F C.field O φ G h_le_170
    obtain ⟨C', e, he, ⟨f⟩, -⟩ := analytic_polynomial_condition_13 F C.field φ G' (h_arg_8532 F C).1 hφ
    obtain ⟨e2, intertwine_transformed_operator⟩ := (h_arg_9613 F C C').2 ⟨f.symm⟩
    refine ⟨G.X, G.t, CategoryStruct.comp e2.hom (CategoryStruct.comp e.hom i'),
      hsmooth (fun ψ hψ => (eval2_smul_of_is_homogeneous ψ hψ).1), h_loc_758 (fun ψ hψ => (eval2_smul_of_is_homogeneous ψ hψ).2), ?_⟩
    have sq : IsPullback (CategoryStruct.comp e2.hom e.hom) C.hom G'.t (CategoryStruct.id _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, intertwine_transformed_operator]⟩
    simpa using sq.paste_horiz h_loc_25035

end w_arith.SmoothCurve_1
