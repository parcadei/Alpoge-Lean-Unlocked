import P.ValuationEstimateOfLocalCoordinates_M07611
import P.Place_M10993

namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 PlaneModel_1 MvPolynomial IntermediateField

def intermediate_field_equation_condition : Prop := ∀ G : MvPolynomial (Fin 2) Alg_100, HasLargeHeight_1 G ↔ Irreducible G ∧
  ∃ (C : SmoothCurve_1 Alg_100) (x y : C.field), Transcendental Alg_100 x ∧ Alg_100⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.prime_matrix_condition_of_siegel_geometry

theorem genus_eq_iff_exists_differential_basis {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (g : ℕ) : PlaneModel_1.Genus_1 Ω g ↔ has_bounded_polynomial_representation.V.Genus_1 Alg_100 Ω g :=
  exists_congr fun _ => forall₂_congr fun D _ => by
    rw [show Submodule.span Alg_100 {f : Ω | ∀ v : Place_1 Ω, v.1 f ≤ WithZero.exp (D v)} = has_bounded_polynomial_representation.V.galois_double_theta_translate (k := Alg_100) D from
      (has_bounded_polynomial_representation.V.galois_double_theta_translate (k := Alg_100) D).span_eq]
    rfl

theorem sharp_mordell_of_plane_model {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] {G : MvPolynomial (Fin 2) Alg_100} {x y : Ω} (ne : G ≠ 0)
    (tr : Transcendental Alg_100 x) (top : Alg_100⟮x, y⟯ = ⊤) (zero : aeval ![x, y] G = 0) : sharp_mordell_conjecture Alg_100 Ω := by
  have alg : IsAlgebraic Alg_100⟮x⟯ y := by
    by_contra h
    have one : AlgebraicIndependent Alg_100 ![x] := algebraicIndependent_iff_transcendental.2 tr
    have h' : Transcendental (Algebra.adjoin Alg_100 (Set.range ![x])) y := by
      rw [← transcendental_adjoin_iff, Matrix.range_cons_empty]
      exact h
    have two := (one.option_iff_transcendental y).2 h'
    have three : AlgebraicIndependent Alg_100 ![x, y] := by
      convert two.comp ![some 0, none] (by decide) using 1
      ext i
      fin_cases i <;> rfl
    exact ne (algebraicIndependent_iff.1 three G zero)
  have := adjoin.finiteDimensional alg.isIntegral
  have e : Alg_100⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective Alg_100 (by rw [adjoin_simple_adjoin_simple, top]; rfl)
  exact ⟨x, tr, ((equivOfEq e).trans topEquiv).toLinearEquiv.finiteDimensional⟩

theorem intermediate_field_equation_of_geometric_hyps (T : GeometricAuxiliaryHypotheses) : intermediate_field_equation_condition := fun G => and_congr_right fun minimal_relation_of_independent_eval => by
  constructor
  · rintro ⟨Ω, _, _, x, y, g, tr, top, zero, two, gen⟩
    have fn : IsFunctionField_1 Alg_100 Ω := ⟨sharp_mordell_of_plane_model minimal_relation_of_independent_eval.ne_zero tr top zero, fun a ha =>
      minpoly.mem_range_of_degree_eq_one Alg_100 a
        (IsAlgClosed.degree_eq_one_of_irreducible Alg_100 (minpoly.irreducible ha.isIntegral))⟩
    obtain ⟨C, ⟨e⟩⟩ := T.number_field_matrix_result Alg_100 Ω fn
    have h := (T.transport Alg_100 _ _ e.symm _).1 (T.differential_membership_iff Alg_100 C).2.2.1
    have := lie_word_functional_of_degree h
    refine ⟨C, e.symm x, e.symm y, fun a => tr (by simpa using a.algHom (e : _ →ₐ[Alg_100] Ω)), ?_, e.injective ?_,
      two.trans (((genus_eq_iff_exists_differential_basis g).1 gen).eq.trans (genus_eq_of_representation T.standard h)).le⟩
    · have := congrArg (IntermediateField.map (e.symm : Ω →ₐ[Alg_100] C.field)) top
      rw [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] at this
      exact this.trans (AlgHom.fieldRange_eq_top.2 e.symm.surjective)
    · have : (e : _ →ₐ[Alg_100] Ω).comp (aeval ![e.symm x, e.symm y]) = aeval ![x, y] := by
        ext i
        fin_cases i <;> simp
      exact ((AlgHom.congr_fun this G).trans zero).trans (map_zero e).symm
  · rintro ⟨C, x, y, tr, top, zero, two⟩
    have h := (T.differential_membership_iff Alg_100 C).2.2.1
    have := lie_word_functional_of_degree h
    exact ⟨_, _, _, x, y, _, tr, top, zero, two, (genus_eq_iff_exists_differential_basis _).2 (genus_eq_of_representation T.standard h ▸ has_bounded_polynomial_representation.V.genus_of_minpoly_criterion)⟩

end w_arith.SmoothCurve_1
