module
public import P.SectionsAlgebra_M77610

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry Order

private lemma exists_krull_dim_eq_trdeg (F R : Type) [Field F] [CommRing R] [IsDomain R]
    [Algebra F R] [Algebra.FiniteType F R] :
    ∃ n : ℕ, ringKrullDim R = n ∧ Algebra.trdeg F R = n := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg F R
  let _ : Algebra (MvPolynomial (Fin s) F) R := g.toRingHom.toAlgebra
  have : IsScalarTower F (MvPolynomial (Fin s) F) R :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) F) R := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) F) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hdim : ringKrullDim (MvPolynomial (Fin s) F) = s := by
    simp [ringKrullDim_eq_zero_of_field]
  refine ⟨s, le_antisymm ?_ ?_, ?_⟩
  · rw [← hdim]
    exact krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin s) F) R))
      fun P Q h => Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin s) F) h
  · obtain ⟨l, hl⟩ := (le_krullDim_iff (n := s)).1 (le_of_eq hdim.symm)
    obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (R := MvPolynomial (Fin s) F) (S := R) l.head.asIdeal ⊥ (by
        rw [Ideal.under_bot]
        · exact bot_le)
    have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    rw [← hl, ← hL]
    exact L.length_le_krullDim
  · have h1 : Algebra.trdeg F (MvPolynomial (Fin s) F) = s := by
      simp [MvPolynomial.trdeg_of_isDomain]
    have h2 : Algebra.trdeg (MvPolynomial (Fin s) F) R = 0 := trdeg_eq_zero
    rw [← trdeg_add_eq F (MvPolynomial (Fin s) F) (A := R), h1, h2, add_zero]

private lemma topological_krull_dim_eq (Y : Scheme) :
    topologicalKrullDim Y = krullDim Y := by
  let _ : PartialOrder Y := specializationOrder Y
  exact krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))

private lemma affine_krull_dim_le {Y : Scheme} (U : Y.affineOpens) :
    ringKrullDim Γ(Y, U) ≤ topologicalKrullDim Y := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Y, U)]
  change topologicalKrullDim (Spec Γ(Y, U)) ≤ _
  rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph]
  exact topologicalKrullDim_subspace_le Y U

private lemma coheight_le_affine_krull_dim {Y : Scheme} (U : Y.affineOpens) (x : Y)
    (hx : x ∈ (U : Y.Opens)) : (coheight x : WithBot ℕ∞) ≤ ringKrullDim Γ(Y, U) := by
  have h := coheight_eq_of_isOpenImmersion (U : Y.Opens).ι (x := (⟨x, hx⟩ : (U : Y.Opens)))
  have hx' : (U : Y.Opens).ι ⟨x, hx⟩ = x := rfl
  rw [hx'] at h
  rw [h, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Y, U)]
  change _ ≤ topologicalKrullDim (Spec Γ(Y, U))
  rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph,
    topological_krull_dim_eq]
  exact coheight_le_krullDim _

namespace AbelianVariety_1

variable {F : Type} [Field F]

private lemma abelian_affine_sections_dimension (A : AbelianVariety_1 F) (U : A.toOver.left.Opens)
    (hU : IsAffineOpen U) :
    letI := A.sections_algebra U
    Algebra.FiniteType F Γ(A.toOver.left, U) := by
  have h := A.toOver.hom.finiteType_appLE (isAffineOpen_top _) hU le_top
  have hs : (Scheme.ΓSpecIso (.of F)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of F)).symm.commRingCatIsoToRingEquiv.surjective
  exact h.comp hs

private lemma basic_open_algebra_map_compatible (A : AbelianVariety_1 F) (U : A.toOver.left.Opens)
    [Nonempty U] :
    letI := A.sections_algebra U
    IsScalarTower F Γ(A.toOver.left, U) A.coordinate_field_of_two_families := by
  let _ := A.sections_algebra U
  apply IsScalarTower.of_algebraMap_eq'
  change ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
      A.toOver.left.germToFunctionField ⊤).hom =
    (A.toOver.left.germToFunctionField U).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫
      A.toOver.hom.appTop ≫ A.toOver.left.presheaf.map (homOfLE le_top).op).hom
  rw [← CommRingCat.hom_comp, Category.assoc, Category.assoc, TopCat.Presheaf.germ_res]

private lemma exists_affine_dimension_and_trdeg (A : AbelianVariety_1 F) (U : A.toOver.left.Opens)
    (hU : IsAffineOpen U) [Nonempty U] :
    ∃ n : ℕ, ringKrullDim Γ(A.toOver.left, U) = n ∧ Algebra.trdeg F A.coordinate_field_of_two_families = n := by
  let _ := A.sections_algebra U
  have := A.abelian_affine_sections_dimension U hU
  have := A.basic_open_algebra_map_compatible U
  have := functionField_isFractionRing_of_isAffineOpen A.toOver.left U hU
  have : FaithfulSMul F Γ(A.toOver.left, U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have : FaithfulSMul Γ(A.toOver.left, U) A.coordinate_field_of_two_families :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (A.toOver.left.germToFunctionField_injective U)
  have : Algebra.IsAlgebraic Γ(A.toOver.left, U) A.coordinate_field_of_two_families :=
    IsLocalization.isAlgebraic A.coordinate_field_of_two_families (nonZeroDivisors Γ(A.toOver.left, U))
  obtain ⟨n, h1, h2⟩ := exists_krull_dim_eq_trdeg F Γ(A.toOver.left, U)
  refine ⟨n, h1, ?_⟩
  have h3 : Algebra.trdeg Γ(A.toOver.left, U) A.coordinate_field_of_two_families = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq F Γ(A.toOver.left, U) (A := A.coordinate_field_of_two_families), h3, add_zero, h2]

private lemma abelian_dim_eq_trdeg (A : AbelianVariety_1 F) :
    ∃ n : ℕ, topologicalKrullDim A.toOver.left = n ∧ Algebra.trdeg F A.coordinate_field_of_two_families = n := by
  have hcover (y : A.toOver.left) :
      ∃ V : A.toOver.left.affineOpens, y ∈ (V : A.toOver.left.Opens) := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      A.toOver.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact ⟨⟨V, hV⟩, hyV⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty A.toOver.left)
  obtain ⟨W, hxW⟩ := hcover x
  have : Nonempty (W : A.toOver.left.Opens) := ⟨⟨x, hxW⟩⟩
  obtain ⟨n, hn, trace_bound_of_entry_bounds⟩ := A.exists_affine_dimension_and_trdeg W W.2
  refine ⟨n, le_antisymm ?_ (hn ▸ affine_krull_dim_le W), trace_bound_of_entry_bounds⟩
  rw [topological_krull_dim_eq, krullDim_eq_iSup_coheight]
  refine iSup_le fun y => ?_
  obtain ⟨V, hyV⟩ := hcover y
  have : Nonempty (V : A.toOver.left.Opens) := ⟨⟨y, hyV⟩⟩
  obtain ⟨m, hm, h_loc_1143⟩ := A.exists_affine_dimension_and_trdeg V V.2
  have hmn : m = n := by exact_mod_cast h_loc_1143.symm.trans trace_bound_of_entry_bounds
  exact (coheight_le_affine_krull_dim V y hyV).trans (by rw [hm, hmn])

end AbelianVariety_1

theorem scheme_field_condition_3 : scheme_condition_5 := by
  intro F _ A
  obtain ⟨n, hdim, trace_bound_of_entry_bounds⟩ := A.abelian_dim_eq_trdeg
  have : A.dim = n := by
    simp [AbelianVariety_1.dim, hdim]
  rw [trace_bound_of_entry_bounds, this]

end w_arith.AbelianHeights_1
