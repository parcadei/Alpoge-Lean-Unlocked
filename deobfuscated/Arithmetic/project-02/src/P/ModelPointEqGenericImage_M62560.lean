import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



open CategoryTheory AlgebraicGeometry SchemeFamilyOverRationals
theorem chart_square_is_pushout {Φ : SchemeFamilyOverRationals} {E : Type} [Field E] (φ : Φ.DifferentialMatrixModel E) (P : Φ.FinitePadicDifferentialData)
    (hV : ⊤ ≤ φ.t ⁻¹ᵁ P.V) :
    IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    IsPushout (Φ.π.appLE P.V P.U P.le) (φ.t.appLE P.V ⊤ hV)
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl) (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top) := by
  have H := Scheme.Hom.isPullback_resLE φ.isPullback (US := P.V) (UT := ⊤) (UX := P.U) hV P.le
    (UY := φ.i ⁻¹ᵁ P.U) (by simp)
  have : IsAffine P.U := P.affine
  have : IsAffine P.V := P.is_affine_open
  have : IsAffine (⊤ : (Spec (.of E)).Opens) := isAffineOpen_top _
  refine ⟨IsAffine.of_isPullback H, ?_⟩
  have : IsAffine (φ.i ⁻¹ᵁ P.U) := IsAffine.of_isPullback H
  refine (isPushout_appTop_of_isPullback H).of_iso P.V.topIso P.U.topIso
    (⊤ : (Spec (.of E)).Opens).topIso
    (φ.i ⁻¹ᵁ P.U).topIso ?_ ?_ ?_ ?_
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm

theorem generic_section_has_germ_value (Y : Scheme.{0}) [IsIntegral Y] (W : Y.Opens)
    (h : genericPoint Y ∈ W)
    (s : Γ(Y, W)) : section_has_value (generic_point_morphism Y) s (Y.presheaf.germ W (genericPoint Y) h s) := by
  have e : generic_point_morphism Y = Spec.map (𝟙 _) ≫ Y.fromSpecStalk (genericPoint Y) := by simp [generic_point_morphism]
  unfold section_has_value
  rw [e]
  have h' : (Spec.map (𝟙 (Y.presheaf.stalk (genericPoint Y))) ≫ Y.fromSpecStalk (genericPoint Y))
      (IsLocalRing.closedPoint _) ∈ W := by simpa using h
  refine ⟨h', ?_⟩
  have := ConcreteCategory.congr_hom
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
      (𝟙 (Y.presheaf.stalk (genericPoint Y))) W h') s
  rw [CategoryTheory.comp_apply] at this
  exact this

theorem section_value_of_app {T : Scheme.{0}} {L : Type} [Field L] (t : Spec (.of L) ⟶ T)
    (V : T.Opens) (hV : ⊤ ≤ t ⁻¹ᵁ V) (g : Γ(T, V)) :
    section_has_value t g ((Scheme.ΓSpecIso (.of L)).hom (t.appLE V ⊤ hV g)) := by
  have h : combine_projector_height_bounds t ∈ V := hV trivial
  refine ⟨h, ?_⟩
  have := ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo t V h) g
  rw [CategoryTheory.comp_apply] at this
  refine this.trans ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appLE, CategoryTheory.comp_apply]
  rfl

theorem field_map_eq_germ {F : Type} [Field F] (C : SmoothCurve_1 F) (W : C.X.Opens)
    (h : genericPoint C.X ∈ W) (s : Γ(Spec (.of F), ⊤)) :
    algebraMap F C.field ((Scheme.ΓSpecIso (.of F)).hom s) =
      C.X.presheaf.germ W _ h (C.hom.appLE ⊤ W le_top s) := by
  show SmoothCurve_1.constants_1 C.hom _ = _
  simp [SmoothCurve_1.constants_1, Scheme.Hom.appLE, Scheme.Hom.appTop]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem generic_morphism_image (Y : Scheme.{0}) [IsIntegral Y] :
    combine_projector_height_bounds (generic_point_morphism Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

theorem model_point_eq_generic_image {Φ : SchemeFamilyOverRationals} {E : Type} [Field E] (φ : Φ.DifferentialMatrixModel E) :
    combine_projector_height_bounds φ.q = φ.i (genericPoint φ.C.X) := by
  show φ.i (combine_projector_height_bounds (generic_point_morphism φ.C.X)) = _
  rw [generic_morphism_image]

theorem preimage_open_eq_top {Φ : SchemeFamilyOverRationals} {E : Type} [Field E] (φ : Φ.DifferentialMatrixModel E) (P : Φ.FinitePadicDifferentialData)
    (h : combine_projector_height_bounds φ.q ∈ P.U) : ⊤ ≤ φ.t ⁻¹ᵁ P.V := by
  intro x _
  have hx : x = φ.C.hom (genericPoint φ.C.X) := Subsingleton.elim _ _
  have hw : Φ.π (φ.i (genericPoint φ.C.X)) = φ.t (φ.C.hom (genericPoint φ.C.X)) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, φ.isPullback.w]
  show φ.t x ∈ P.V
  rw [hx, ← hw]
  exact P.le (model_point_eq_generic_image φ ▸ h)

theorem rational_function_value_of_germ (dual_integrality_2 : ded_100) (witt_scheme_condition : ultrascale_valuation_condition) {Φ : SchemeFamilyOverRationals}
    {E : Type} [Field E] (φ : Φ.DifferentialMatrixModel E) (P : Φ.FinitePadicDifferentialData) (h : combine_projector_height_bounds φ.q ∈ P.U)
    (hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U) (b : P.B) :
    has_rational_function_value φ.q (P.ι b) (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) := by
  have hu : combine_projector_height_bounds (generic_point_morphism φ.C.X) ∈ φ.i ⁻¹ᵁ P.U := by
    rw [generic_morphism_image]; exact hg
  have hs := ((witt_scheme_condition φ.C.X (φ.i ⁻¹ᵁ P.U) φ.C.field).1 (generic_point_morphism φ.C.X)).2.2 Φ.X φ.i P.U
    le_rfl b
    (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) hu
  exact ((dual_integrality_2 Φ.X φ.C.field φ.q).2.1 P.U P.mem b _ h).2
    (hs.1 (generic_section_has_germ_value _ _ hg _))

theorem generic_point_criterion_1 : lifting_condition := by
  intro _ _ dual_integrality_2 witt_scheme_condition _ _ Φ E _ _ φ P
  refine ⟨fun h => ?_, fun t ρ hr => ?_⟩
  · have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
      show φ.i _ ∈ P.U
      rw [← model_point_eq_generic_image]
      exact h
    have htop := preimage_open_eq_top φ P h
    refine ⟨(φ.t.appLE P.V ⊤ htop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom,
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl ≫ φ.C.X.presheaf.germ _ _ hg).hom, h, fun g => ?_,
      fun b => ?_⟩
    · exact section_value_of_app φ.t P.V htop g
    · exact rational_function_value_of_germ dual_integrality_2 witt_scheme_condition φ P h hg b
  obtain ⟨h, ht, hρ⟩ := hr
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
    show φ.i _ ∈ P.U
    rw [← model_point_eq_generic_image]
    exact h
  have htop := preimage_open_eq_top φ P h
  obtain ⟨h_loc_18154, hpo⟩ := chart_square_is_pushout φ P htop
  let ConvexEquivariantParametrization := φ.C.X.presheaf.germ (φ.i ⁻¹ᵁ P.U) _ hg
  have sublattice_degree_inequalities : ∀ b, ρ b = ConvexEquivariantParametrization (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b) := by
    intro b
    obtain ⟨⟨ψ, hψ, -⟩, -⟩ := dual_integrality_2 Φ.X φ.C.field φ.q
    obtain ⟨h1, e1⟩ := (hψ _ _).1 (hρ b)
    obtain ⟨h2, e2⟩ := (hψ _ _).1 (rational_function_value_of_germ dual_integrality_2 witt_scheme_condition φ P h hg b)
    exact e1.symm.trans e2
  have modular_matrix_family : ∀ g, t g = (Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop g) := by
    intro g
    obtain ⟨h1, e1⟩ := ht g
    obtain ⟨h2, e2⟩ := section_value_of_app φ.t P.V htop g
    exact e1.symm.trans e2
  have two_mul_I_ne_zero : ∀ c : E, algebraMap E φ.C.field c =
      ConvexEquivariantParametrization (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top ((Scheme.ΓSpecIso (.of E)).inv c)) := by
    intro c
    rw [← field_map_eq_germ φ.C _ hg]
    simp
  have hw : ∀ a, φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl (Φ.π.appLE P.V P.U P.le a) =
      φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top (φ.t.appLE P.V ⊤ htop a) := by
    intro a
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hpo.w]
  have h_loc_2328 : ρ.comp (algebraMap P.A P.B) = (algebraMap E φ.C.field).comp t := by
    refine RingHom.ext fun a => ?_
    refine (sublattice_degree_inequalities (Φ.π.appLE P.V P.U P.le a)).trans ((congrArg ConvexEquivariantParametrization (hw a)).trans ?_)
    show _ = algebraMap E φ.C.field (t a)
    rw [modular_matrix_family a, two_mul_I_ne_zero]
    simp
  have hsub : ∀ x ∈ Algebra.adjoin E (Set.range ρ), x ∈ Set.range ConvexEquivariantParametrization := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨_, (sublattice_degree_inequalities b).symm⟩
    | algebraMap r => exact ⟨_, (two_mul_I_ne_zero r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  let h_le_8770 := Algebra.adjoin E (Set.range ρ)
  let finite_intersection_property : Γ(Φ.X, P.U) ⟶ CommRingCat.of h_le_8770 :=
    CommRingCat.ofHom (ρ.codRestrict h_le_8770 fun b => Algebra.subset_adjoin ⟨b, rfl⟩)
  let exists_kernel_vector_detecting_rows : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of h_le_8770 :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E h_le_8770)
  have kw : Φ.π.appLE P.V P.U P.le ≫ finite_intersection_property = φ.t.appLE P.V ⊤ htop ≫ exists_kernel_vector_detecting_rows := by
    ext a
    show ρ (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E φ.C.field ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun h_loc_2328 a).trans (congrArg (algebraMap E φ.C.field) (modular_matrix_family a))
  have com_102 : ∀ a, ConvexEquivariantParametrization a = ((hpo.desc finite_intersection_property exists_kernel_vector_detecting_rows kw) a : h_le_8770) := by
    have : hpo.desc finite_intersection_property exists_kernel_vector_detecting_rows kw ≫ CommRingCat.ofHom h_le_8770.val.toRingHom = ConvexEquivariantParametrization := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc]
        ext b
        exact sublattice_degree_inequalities b
      · rw [hpo.inr_desc_assoc]
        ext s
        exact field_map_eq_germ φ.C _ hg s
    intro a
    rw [← this]
    rfl
  have h_loc_2874 : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = exists_polynomial_of_independent_ratios (φ.i ⁻¹ᵁ P.U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := hsub x hx
      exact ⟨hg, a, rfl⟩
    · rintro ⟨h', a, rfl⟩
      show ConvexEquivariantParametrization a ∈ _
      rw [com_102 a]
      exact ((hpo.desc finite_intersection_property exists_kernel_vector_detecting_rows kw) a).2
  have h_loc_10318 : IntermediateField.adjoin E (Set.range ρ) = ⊤ := by
    have : Nonempty (φ.i ⁻¹ᵁ P.U) := ⟨⟨_, hg⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen φ.C.X _ h_loc_18154
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(φ.C.X, φ.i ⁻¹ᵁ P.U)) x
    have mem : ∀ c : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U),
        algebraMap _ φ.C.field c ∈ IntermediateField.adjoin E (Set.range ρ) := by
      intro c
      apply IntermediateField.algebra_adjoin_le_adjoin
      show ConvexEquivariantParametrization c ∈ _
      rw [com_102 c]
      exact ((hpo.desc finite_intersection_property exists_kernel_vector_detecting_rows kw) c).2
    exact div_mem (mem a) (mem b)
  refine ⟨⟨h_loc_2328, h_loc_10318⟩, h_loc_18154, h_loc_2874, fun R _ _ ν hν => ?_⟩
  let h_loc_11570 : Γ(Φ.X, P.U) ⟶ CommRingCat.of R := CommRingCat.ofHom ν
  let h_loc_14863 : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of R :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E R)
  have h_loc_556 : Φ.π.appLE P.V P.U P.le ≫ h_loc_11570 = φ.t.appLE P.V ⊤ htop ≫ h_loc_14863 := by
    ext a
    show ν (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E R ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun hν a).trans (congrArg (algebraMap E R) (modular_matrix_family a))
  let d := hpo.desc h_loc_11570 h_loc_14863 h_loc_556
  have hinj : Function.Injective ConvexEquivariantParametrization := germ_injective_of_isIntegral _ _ hg
  let e : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U) ≃+* ConvexEquivariantParametrization.hom.range := RingEquiv.ofBijective ConvexEquivariantParametrization.hom.rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), ConvexEquivariantParametrization.hom.rangeRestrict_surjective⟩
  let incl : h_le_8770 →+* ConvexEquivariantParametrization.hom.range :=
    h_le_8770.val.toRingHom.codRestrict _ fun w => RingHom.mem_range.2 (hsub w.1 w.2)
  let mu_ne_zero : h_le_8770 →+* R := d.hom.comp (e.symm.toRingHom.comp incl)
  have he : ∀ a (w : h_le_8770), ConvexEquivariantParametrization a = w → e.symm (incl w) = a := by
    intro a w haw
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    exact haw.symm
  refine ⟨{ mu_ne_zero with commutes' := fun c => ?_ }, fun a => ?_⟩
  · show d (e.symm (incl (algebraMap E h_le_8770 c))) = algebraMap E R c
    rw [he _ (algebraMap E h_le_8770 c) (two_mul_I_ne_zero c).symm]
    have := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (.of E)).inv c)) (hpo.inr_desc h_loc_11570 h_loc_14863 h_loc_556)
    exact this.trans (by simp [h_loc_14863])
  · show d (e.symm (incl ⟨ρ a, _⟩)) = ν a
    rw [he _ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ (sublattice_degree_inequalities a).symm]
    have := congrArg (fun m => m.hom a) (hpo.inl_desc h_loc_11570 h_loc_14863 h_loc_556)
    exact this

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
