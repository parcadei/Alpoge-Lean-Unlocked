import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace exists_smooth_curve_with_compatible_charts

open CategoryTheory AlgebraicGeometry

attribute [local instance] ReciprocalAffineCharts.first_chart_condition ReciprocalAffineCharts.second_chart_condition

theorem coordinate_pow_eq_sum {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : ReciprocalAffineCharts R φ) :
    G.a.opensRange ⊔ G.b.opensRange = ⊤ := by
  ext x
  have hx : x ∈ Set.range G.a ∪ Set.range G.b := G.cover ▸ Set.mem_univ x
  simpa using hx

theorem jacobian_common_zero {R K : Type} [CommRing R] [Field K] [Algebra R K] {φ : K} (G : ReciprocalAffineCharts R φ)
    (ha : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (exists_seq_lift_with_algebraic_extension R φ)))
    (hb : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (exists_seq_lift_with_algebraic_extension R φ⁻¹))) :
    SmoothOfRelativeDimension 1 G.t := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun i : Bool => cond i G.a.opensRange G.b.opensRange) ?_ ?_
  · rw [iSup_bool_eq]
    exact coordinate_pow_eq_sum G
  · intro i
    cases i
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.b (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.inr_desc_1]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr hb
    · dsimp only [cond]
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac G.a (Scheme.Opens.ι _) (by simp),
        Category.assoc]
      refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
      rw [G.reduced_period_matrix_estimate]
      exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr ha

theorem field {F K : Type} [Field F] [Field K] [Algebra F K] {φ : K} (G : ReciprocalAffineCharts F φ)
    [IsIntegral G.X] (hA : AffineDedekindModel (exists_seq_lift_with_algebraic_extension F φ)) :
    ∃ e : G.X.functionField ≃+* K, ∀ c, e (constants_1 G.t c) = algebraMap F K c := by
  have := hA.fraction
  let gp := genericPoint (Spec (.of (exists_seq_lift_with_algebraic_extension F φ)))
  have hgp : G.a gp = genericPoint G.X := genericPoint_eq_of_isOpenImmersion G.a
  have commuting_matrix_polynomial_relation : G.a gp ⤳ genericPoint G.X := hgp ▸ specializes_rfl
  have : IsIso (G.X.presheaf.stalkSpecializes commuting_matrix_polynomial_relation) :=
    (G.X.presheaf.stalkCongr (.of_eq hgp.symm)).isIso_hom
  let ψ : G.X.functionField ⟶ (Spec (.of (exists_seq_lift_with_algebraic_extension F φ))).functionField :=
    G.X.presheaf.stalkSpecializes commuting_matrix_polynomial_relation ≫ G.a.stalkMap gp
  let e1 : G.X.functionField ≃+* (Spec (.of (exists_seq_lift_with_algebraic_extension F φ))).functionField :=
    (asIso ψ).commRingCatIsoToRingEquiv
  have : IsDomain (CommRingCat.of (exists_seq_lift_with_algebraic_extension F φ)) := inferInstanceAs (IsDomain (exists_seq_lift_with_algebraic_extension F φ))
  let _ : Algebra (CommRingCat.of (exists_seq_lift_with_algebraic_extension F φ)) (Spec (.of (exists_seq_lift_with_algebraic_extension F φ))).functionField :=
    instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (exists_seq_lift_with_algebraic_extension F φ))
  have := functionField_isFractionRing_of_affine (CommRingCat.of (exists_seq_lift_with_algebraic_extension F φ))
  let _ : Algebra (CommRingCat.of (exists_seq_lift_with_algebraic_extension F φ)) K := inferInstanceAs (Algebra (exists_seq_lift_with_algebraic_extension F φ) K)
  have : IsFractionRing (CommRingCat.of (exists_seq_lift_with_algebraic_extension F φ)) K := hA.fraction
  let e2 := IsLocalization.algEquiv (nonZeroDivisors (CommRingCat.of (exists_seq_lift_with_algebraic_extension F φ)))
    (Spec (.of (exists_seq_lift_with_algebraic_extension F φ))).functionField K
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ G.t.appTop ≫
      G.X.presheaf.germ ⊤ (genericPoint G.X) (by simp) ≫ ψ =
      CommRingCat.ofHom (algebraMap F (exists_seq_lift_with_algebraic_extension F φ)) ≫
        StructureSheaf.toStalk (exists_seq_lift_with_algebraic_extension F φ) gp := by
    simp only [ψ]
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
    change _ ≫ (G.a ≫ G.t).appTop ≫ _ = _
    rw [G.reduced_period_matrix_estimate]
    change (Scheme.ΓSpecIso (.of F)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap F (exists_seq_lift_with_algebraic_extension F φ)))).appTop ≫
      (Spec (.of (exists_seq_lift_with_algebraic_extension F φ))).presheaf.germ ⊤ gp (by simp) = _
    rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  refine ⟨e1.trans e2.toRingEquiv, fun c => ?_⟩
  have h1 : e1 (constants_1 G.t c) = algebraMap (CommRingCat.of (exists_seq_lift_with_algebraic_extension F φ))
      (Spec (.of (exists_seq_lift_with_algebraic_extension F φ))).functionField (algebraMap F (exists_seq_lift_with_algebraic_extension F φ) c) :=
    congrArg (fun f => f.hom c) key
  rw [RingEquiv.trans_apply, h1]
  exact e2.commutes _

end exists_smooth_curve_with_compatible_charts

theorem scheme_field_condition_2 : field_extension_condition_2 := by
  intro hE h_loc_3615 h_arg_685 hSR h_loc_7162 h_mem_1697 F K _ _ _ _ φ G hK hφ
  have hV : sharp_mordell_conjecture F K := hK.1
  have h_le_170 : φ ≠ 0 := hφ.ne_zero
  have h_loc_2392 : Transcendental F φ⁻¹ := fun h => hφ (by simpa using h.inv)
  have hcov := (h_arg_685 F K hV φ hφ).1
  have hfin : ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin F {ψ})
      (integralClosure (Algebra.adjoin F {ψ}) K) := by
    rintro ψ (rfl | rfl)
    · exact (hE.closure F K _ hφ ((h_loc_3615 F K hV).1 _ hφ)).1
    · exact (hE.closure F K _ h_loc_2392 ((h_loc_3615 F K hV).1 _ h_loc_2392)).1
  have : AlgebraicGeometry.IsProper G.t := (h_loc_7162 F K φ G h_le_170).1 hfin
  have : AlgebraicGeometry.SmoothOfRelativeDimension 1 G.t :=
    exists_smooth_curve_with_compatible_charts.jacobian_common_zero G (hSR F K hV _ hcov.1).2 (hSR F K hV _ hcov.2.1).2
  have : AlgebraicGeometry.GeometricallyIntegral G.t := h_mem_1697 F K φ G hK hφ
  let C : SmoothCurve_1 F := ⟨G.X, G.t⟩
  have : AlgebraicGeometry.IsIntegral G.X := SmoothCurve_1.instIsIntegralX C
  obtain ⟨e, he⟩ := exists_smooth_curve_with_compatible_charts.field (G := G) hcov.1
  have := G.first_chart_condition; have := G.second_chart_condition
  exact ⟨C, CategoryTheory.Iso.refl _, by simp [C],
    (letI : Algebra F C.field := (constants_1 C.hom).toAlgebra; ⟨{ e with commutes' := he }⟩),
    G.a.opensRange, G.b.opensRange, AlgebraicGeometry.isAffineOpen_opensRange _,
    AlgebraicGeometry.isAffineOpen_opensRange _, exists_smooth_curve_with_compatible_charts.coordinate_pow_eq_sum G⟩

end w_arith.SmoothCurve_1
