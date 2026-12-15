module
public import P.IntermediateFieldHypothesis_M26425

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma eq_top_of_mem_simple_generator {F : Type} [Field F] [NumberField F] (x : F)
    (S : Subfield (IntermediateField.adjoin ℚ {x}))
    (hS : (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
      IntermediateField.adjoin ℚ {x}) ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨y, hy⟩ -
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hS
  | algebraMap c =>
    change algebraMap ℚ (IntermediateField.adjoin ℚ {x}) c ∈ S
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S c
  | add z w _ _ hz hw => exact S.add_mem hz hw
  | inv z _ hz => exact S.inv_mem hz
  | mul z w _ _ hz hw => exact S.mul_mem hz hw

theorem intermediate_number_field_criterion_1 : tower_intermediate_field_descent_condition := by
  intro exists_mvpolynomial_of_bivariate F _ _ x
  obtain ⟨e, he⟩ := exists_mvpolynomial_of_bivariate 0
  let ξ : IntermediateField.adjoin ℚ {x} :=
    ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let φ : Γ(base_scheme_1, standard_chart 0) →+* IntermediateField.adjoin ℚ {x} :=
    (Polynomial.aeval ξ).toRingHom.comp e.toRingHom
  have hU : IsAffineOpen (standard_chart 0) :=
    Proj.isAffineOpen_basicOpen _ _ (variable_mem_degree_one 0) one_pos
  let f : Spec (CommRingCat.of (IntermediateField.adjoin ℚ {x})) ⟶ base_scheme_1 :=
    Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  let pt := f (IsLocalRing.closedPoint (CommRingCat.of (IntermediateField.adjoin ℚ {x})))
  let ψ : base_scheme_1.residueField pt ⟶ _ :=
    base_scheme_1.descResidueField (Scheme.stalkClosedPointTo f)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : pt ∈ standard_chart 0 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  have h1 : base_scheme_1.presheaf.germ (standard_chart 0) pt exists_ad_nilpotent_eigenvector_of_row_pairings ≫
      base_scheme_1.residue pt ≫ ψ = CommRingCat.ofHom φ := by
    rw [Scheme.residue_descResidueField]
    change base_scheme_1.presheaf.germ (standard_chart 0) pt exists_ad_nilpotent_eigenvector_of_row_pairings ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) = _
    rw [Scheme.stalkClosedPointTo_comp]
    erw [Scheme.Hom.germ_stalkMap_assoc]
    rw [IsAffineOpen.fromSpec_app_self, Category.assoc]
    erw [TopCat.Presheaf.germ_res_assoc, Scheme.germ_stalkClosedPointTo_Spec]
    rw [Iso.inv_hom_id_assoc]
  have key : ∀ σ, ψ.hom ((base_scheme_1.residue pt).hom
      (base_scheme_1.presheaf.germ (standard_chart 0) pt exists_ad_nilpotent_eigenvector_of_row_pairings σ)) = φ σ := fun σ =>
    congrArg (fun g => CommRingCat.Hom.hom g σ) h1
  have hgen : φ (e.symm Polynomial.X) = ξ := by
    change Polynomial.aeval ξ (e (e.symm Polynomial.X)) = ξ
    rw [e.apply_symm_apply, Polynomial.aeval_X]
  have hsurj : Function.Surjective ψ.hom := by
    intro y
    have hS := eq_top_of_mem_simple_generator x ψ.hom.fieldRange
      ⟨_, (key (e.symm Polynomial.X)).trans hgen⟩
    exact (hS ▸ Subfield.mem_top y : y ∈ ψ.hom.fieldRange)
  refine ⟨⟨pt, RingEquiv.ofBijective ψ.hom ⟨ψ.hom.injective, hsurj⟩, fun c => ?_⟩,
    base_scheme_1.presheaf.germ (standard_chart 0) pt exists_ad_nilpotent_eigenvector_of_row_pairings (e.symm Polynomial.X), ?_, ?_⟩
  · exact congrArg (fun g : ℚ →+* IntermediateField.adjoin ℚ {x} => g c)
      (Subsingleton.elim (ψ.hom.comp ((base_scheme_1.residue pt).hom.comp
        ((base_scheme_1.presheaf.germ ⊤ pt trivial).hom.comp rational_proper_integral_scheme.const)))
        (algebraMap ℚ _))
  · refine (he pt exists_ad_nilpotent_eigenvector_of_row_pairings).trans ?_
    change function_field_coordinates (0 + 1) / function_field_coordinates 0 = function_field_coordinates 1
    simp [function_field_coordinates]
  · exact (key _).trans hgen

end w_arith.V.SchemeSetting_1
