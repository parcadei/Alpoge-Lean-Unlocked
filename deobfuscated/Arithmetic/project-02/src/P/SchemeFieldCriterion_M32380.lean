module
public import P.VariableMemDegreeOne_M99097

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def binary_chart_evaluation :
    HomogeneousLocalization.Away binary_polynomial_spaces (X 0 : MvPolynomial (Fin 2) ℚ) →+* ℚ :=
  (IsLocalization.Away.lift (X 0 : MvPolynomial (Fin 2) ℚ)
      (g := MvPolynomial.eval (Pi.single 0 1)) (by simp)).comp
    (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin 2) ℚ)))

private noncomputable def rational_point_of_binary_chart : Spec (CommRingCat.of ℚ) ⟶ base_scheme_1 :=
  Spec.map (CommRingCat.ofHom binary_chart_evaluation) ≫
    Proj.awayι binary_polynomial_spaces (X 0) (variable_mem_degree_one 0) one_pos

theorem scheme_field_criterion : scheme_lifting_condition := by
  set p := Scheme.SpecToEquivOfField ℚ base_scheme_1 rational_point_of_binary_chart
  let s : ℚ →+* base_scheme_1.residueField p.1 :=
    (base_scheme_1.residue p.1).hom.comp ((base_scheme_1.presheaf.germ ⊤ p.1 trivial).hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ rational_structure_map.appTop).hom)
  have hs : ∀ c, p.2.hom (s c) = c := fun c => by
    rw [← RingHom.comp_apply, Subsingleton.elim (p.2.hom.comp s) (RingHom.id ℚ)]
    rfl
  exact ⟨p.1, RingEquiv.ofBijective p.2.hom ⟨p.2.hom.injective, fun c => ⟨s c, hs c⟩⟩, hs⟩

end w_arith.V.SchemeSetting_1
