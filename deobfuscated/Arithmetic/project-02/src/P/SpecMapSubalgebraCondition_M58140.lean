import P.StalkComapEqMap_M72058
import P.SpecMapPolynomialSystem_M11787

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1 MvPolynomial

namespace w_arith.Hyperbolic_1.Log_1.SchemePrimeIdeals

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem spec_map_subalgebra_condition (A : Subalgebra k K) :
    polynomial_system_point_condition (Spec.map (CommRingCat.ofHom A.val.toRingHom)) := by
  intro q
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ _).mp ?_
  intro a ha
  have h0 : (A.val a : K) = 0 := by
    by_contra h
    exact ha (isUnit_iff_ne_zero.mpr h)
  have : a = 0 := Subtype.ext h0
  rw [this]
  exact q.asIdeal.zero_mem

theorem affine_spec_germ_formula (A : Subalgebra k K) (q : Spec (CommRingCat.of A)) (a : A) :
    stalk_to_generic_field (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (spec_map_subalgebra_condition A) q
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = (a : K) := by
  have h1 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (spec_map_subalgebra_condition A q)).hom
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      (Spec (CommRingCat.of A)).presheaf.germ ⊤
        ((Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (universal_witt_vectors K)) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes
      (Spec (CommRingCat.of A)).presheaf (U := ⊤) trivial (spec_map_subalgebra_condition A q)) _
  have h2 := Scheme.Hom.germ_stalkMap_apply (Spec.map (CommRingCat.ofHom A.val.toRingHom)) ⊤
    (universal_witt_vectors K) trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  have h3 : (Spec.map (CommRingCat.ofHom A.val.toRingHom)).app ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (A.val a) :=
    (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom A.val.toRingHom)) a).symm
  have h4 := ConcreteCategory.congr_hom
    (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of K) (x := universal_witt_vectors K)) (A.val a)
  simp only [stalk_to_generic_field, RingHom.comp_apply, CommRingCat.hom_comp]
  rw [h1, h2, h3]
  erw [← h4, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  exact IsLocalization.lift_eq _ _

theorem germ_images_eq_in_generic_field {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : polynomial_system_point_condition η)
    (U : X.Opens) (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    stalk_to_generic_field η hη x (X.presheaf.germ U x hx s) = stalk_to_generic_field η hη y (X.presheaf.germ U y hy s) := by
  have key : ∀ z (hz : z ∈ U), (X.presheaf.stalkSpecializes (hη z)).hom (X.presheaf.germ U z hz s)
      = X.presheaf.germ U (η.base (universal_witt_vectors K)) ((hη z).mem_open U.isOpen hz) s := fun z hz =>
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hz (hη z)) s
  simp only [stalk_to_generic_field, RingHom.comp_apply, CommRingCat.hom_comp, key]

theorem section_pullback_compatibility {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : polynomial_system_point_condition η) (complex_coordinates : polynomial_system_point_condition η') (h : η' ≫ π = η)
    (V : X.Opens) (s : Γ(X, V)) (x' : X') (hx : π.base x' ∈ V) :
    stalk_to_generic_field η' complex_coordinates x' (X'.presheaf.germ (π ⁻¹ᵁ V) x' hx (π.app V s)) =
      stalk_to_generic_field η hη (π.base x') (X.presheaf.germ V (π.base x') hx s) := by
  rw [← Scheme.Hom.germ_stalkMap_apply, stalk_map_generic_compatibility π hη complex_coordinates h]

theorem homogeneous_eval_div_1 {σ : Type} (x : σ → K) (c : σ) {p : MvPolynomial σ k} {d : ℕ}
    (hp : p.IsHomogeneous d) : aeval (fun i => x i / x c) p = aeval x p / x c ^ d := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_div, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : (m.sum fun _ e => e) = d := by
    have := hp (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← exists_weighted_homogeneous_monic_relation]
  rfl

theorem homogeneous_ratio_mem_chart_ring (Y : ProjectiveImageCriterion k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k}
    {d : ℕ} (hp : p.IsHomogeneous d) : aeval Y.x p / Y.x c ^ d ∈ Y.exists_chart_for_parameter_fiber c := by
  rw [← homogeneous_eval_div_1 _ _ hp, ProjectiveImageCriterion.exists_chart_for_parameter_fiber, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem quasi_compact_chart_inclusion {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X} (hι : chart_morphism_condition Y f η ι)
    (b : Fin (Y.M + 1)) : QuasiCompact (ι b) := by
  have hO : ∀ c, IsOpenImmersion (ι c) := fun c => (hι.1 c).1
  refine @HasAffineProperty.of_iSup_eq_top _ _
    AlgebraicGeometry.instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat _ _
    (ι b) _ (fun c => (⟨(ι c).opensRange, isAffineOpen_opensRange _⟩ : X.affineOpens)) ?_ ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨c, q, hq⟩ := hι.2.1 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, q, hq⟩
  · intro c
    refine isCompact_iff_compactSpace.mp ?_
    have hs : ((ι b ⁻¹ᵁ (ι c).opensRange : (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).Opens) :
        Set (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)))) =
        (PrimeSpectrum.basicOpen (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b) :
          Set (PrimeSpectrum (Y.exists_chart_for_parameter_fiber b))) :=
      Set.ext fun q => hι.2.2 b c q
    have hc := PrimeSpectrum.isCompact_basicOpen
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b)
    rw [← hs] at hc
    exact hc

def dehomogenize_chart (Y : ProjectiveImageCriterion k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) : Y.exists_chart_for_parameter_fiber c :=
  ⟨aeval Y.x p / Y.x c ^ d, homogeneous_ratio_mem_chart_ring Y c hp⟩

def homogeneous_chart_ideal_sheaf (Y : ProjectiveImageCriterion k K) (c : Fin (Y.M + 1)) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d) :
    (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber c))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((Ideal.span (Set.range fun l => dehomogenize_chart Y c (hg l))).map
    (Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber c))).inv.hom)

section AffineRatioCover

variable {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
  {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X}
  [∀ b, IsOpenImmersion (ι b)]

theorem generic_point_mem_chart_image (hι : chart_morphism_condition Y f η ι) (c : Fin (Y.M + 1)) :
    η.base (universal_witt_vectors K) ∈ (ι c) ''ᵁ ⊤ := by
  rw [← (hι.1 c).2.2]
  exact ⟨_, trivial, rfl⟩

theorem chart_restriction_on_affine_overlap (hι : chart_morphism_condition Y f η ι) (hη : polynomial_system_point_condition η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (b c : Fin (Y.M + 1)) (l : Fin s) (H : IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤))) :
    (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber c))).inv (dehomogenize_chart Y c (hg l)))) ∈
      (homogeneous_chart_ideal_sheaf Y b hg).ideal ⟨_, H⟩ := by
  set t : Y.exists_chart_for_parameter_fiber b := ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ with ht
  have h_le_5096 : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).inv t) := by
    intro q hq
    rw [basicOpen_eq_of_affine]
    obtain ⟨q', -, hq'⟩ := hq
    exact (hι.2.2 b c q).mp ⟨q', hq'⟩
  have hu : IsUnit ((Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).inv t)) := by
    have h0 := RingedSpace.isUnit_res_basicOpen (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).toRingedSpace
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).inv t)
    have h1 := h0.map ((Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).presheaf.map (homOfLE h_le_5096).op).hom
    convert h1 using 1
    exact (ConcreteCategory.congr_hom ((Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).presheaf.map_comp _ _)
      _)
  obtain ⟨u, hu⟩ := hu
  have tan_101 : (Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom)).base (universal_witt_vectors K) ∈
      (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) := by
    have e : (ι b).base ((Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom)).base (universal_witt_vectors K)) =
        η.base (universal_witt_vectors K) := by
      rw [← (hι.1 b).2.2]
      rfl
    change (ι b).base _ ∈ (ι c) ''ᵁ ⊤
    rw [e]
    exact generic_point_mem_chart_image hι c
  have tangent_size_one_of_height_axioms : (ι c).base ((Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber c).val.toRingHom)).base (universal_witt_vectors K)) ∈
      (ι c) ''ᵁ ⊤ := ⟨_, trivial, rfl⟩
  have h_loc_15061 : ∀ a : Y.exists_chart_for_parameter_fiber b, stalk_to_generic_field _ (spec_map_subalgebra_condition (Y.exists_chart_for_parameter_fiber b)) _
      ((Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).presheaf.germ _ _ tan_101
        ((Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).inv a))) = (a : K) := fun a => by
    rw [TopCat.Presheaf.germ_res_apply]
    exact affine_spec_germ_formula _ _ a
  have valuation_eq_one_iff_mem_and_inv : stalk_to_generic_field _ (spec_map_subalgebra_condition (Y.exists_chart_for_parameter_fiber b)) _
      ((Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).presheaf.germ _ _ tan_101 u.inv) =
      (Y.x c / Y.x b)⁻¹ := by
    have h1 := congrArg (fun z => stalk_to_generic_field _ (spec_map_subalgebra_condition (Y.exists_chart_for_parameter_fiber b)) _
      ((Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).presheaf.germ _ _ tan_101 z)) u.val_inv
    simp only [map_mul, map_one, hu, h_loc_15061 t] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have abs_sum_le_of_forall_le : stalk_to_generic_field _ (spec_map_subalgebra_condition (Y.exists_chart_for_parameter_fiber b)) _
      ((Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).presheaf.germ _ _ tan_101
        ((ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber c))).inv (dehomogenize_chart Y c (hg l)))))) =
      aeval Y.x (g l) / Y.x c ^ d := by
    refine (section_pullback_compatibility (ι b) hη (spec_map_subalgebra_condition (Y.exists_chart_for_parameter_fiber b)) (hι.1 b).2.2 _ _ _ tan_101).trans ?_
    refine (germ_images_eq_in_generic_field η hη _ _ tan_101 tangent_size_one_of_height_axioms).trans ?_
    refine (section_pullback_compatibility (ι c) hη (spec_map_subalgebra_condition (Y.exists_chart_for_parameter_fiber c)) (hι.1 c).2.2 _ _ _
      tangent_size_one_of_height_axioms).symm.trans ?_
    rw [Scheme.Hom.appIso_inv_app_apply]
    erw [TopCat.Presheaf.germ_res_apply]
    exact affine_spec_germ_formula _ _ _
  have key : (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber c))).inv (dehomogenize_chart Y c (hg l)))) =
      (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).inv (dehomogenize_chart Y b (hg l))) *
        u.inv ^ d := by
    apply (stalk_to_generic_injective _ (spec_map_subalgebra_condition (Y.exists_chart_for_parameter_fiber b)) _).comp
      (germ_injective_of_isIntegral _ _ tan_101)
    simp only [Function.comp_apply, map_mul, map_pow]
    rw [abs_sum_le_of_forall_le, h_loc_15061, valuation_eq_one_iff_mem_and_inv]
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    simp only [dehomogenize_chart, inv_div, div_pow]
    field_simp
  rw [key, homogeneous_chart_ideal_sheaf, Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)))

theorem is_affine_open_chart_overlap (hι : chart_morphism_condition Y f η ι) (b c : Fin (Y.M + 1)) :
    IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤)) := by
  have e : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) = (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber b))).inv
        ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩) := by
    rw [basicOpen_eq_of_affine]
    ext q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨q', -, hq'⟩ := h
      exact (hι.2.2 b c q).mp ⟨q', hq'⟩
    · obtain ⟨q', hq'⟩ := (hι.2.2 b c q).mpr h
      exact ⟨q', trivial, hq'⟩
  rw [e]
  exact (isAffineOpen_top _).basicOpen _

variable (ι) in
def homogeneous_ideal_sheaf {s d : ℕ} {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) : X.IdealSheafData :=
  ⨅ b, (homogeneous_chart_ideal_sheaf Y b hg).map (ι b)

theorem comap_chart_eq_local_polynomial_data (hι : chart_morphism_condition Y f η ι) (hη : polynomial_system_point_condition η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) : (homogeneous_ideal_sheaf ι hg).comap (ι c) = homogeneous_chart_ideal_sheaf Y c hg := by
  apply le_antisymm
  · exact (Scheme.IdealSheafData.comap_mono (ι c) (iInf_le _ c)).trans
      (Scheme.IdealSheafData.comap_map_le _ _)
  · apply Scheme.IdealSheafData.le_of_isAffine
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, homogeneous_chart_ideal_sheaf,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [homogeneous_ideal_sheaf, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf]
    intro b
    have := quasi_compact_chart_inclusion hι b
    rw [Scheme.IdealSheafData.ideal_map _ _ _ (is_affine_open_chart_overlap hι b c), Ideal.mem_comap]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    exact chart_restriction_on_affine_overlap hι hη hg b c l _

theorem exists_stalk_representatives_on_chart (hι : chart_morphism_condition Y f η ι) (hη : polynomial_system_point_condition η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) (q : Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber c))) :
    ∃ e : Fin s → X.presheaf.stalk ((ι c).base q),
      (∀ l, stalk_to_generic_field η hη _ (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
        ideal_sheaf_stalk (homogeneous_ideal_sheaf ι hg) ((ι c).base q) = Ideal.span (Set.range e) := by
  have hψ : Function.Bijective ((ι c).stalkMap q).hom :=
    ConcreteCategory.bijective_of_isIso ((ι c).stalkMap q)
  let algebraic_coordinates_of_basis : Fin s → (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber c))).presheaf.stalk q := fun l =>
    (Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber c))).presheaf.germ ⊤ q trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.exists_chart_for_parameter_fiber c))).inv (dehomogenize_chart Y c (hg l)))
  have hinv : ∀ l, ((ι c).stalkMap q).hom ((inv ((ι c).stalkMap q)).hom (algebraic_coordinates_of_basis l)) = algebraic_coordinates_of_basis l :=
    fun l => by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  refine ⟨fun l => (inv ((ι c).stalkMap q)).hom (algebraic_coordinates_of_basis l), fun l => ?_, ?_⟩
  · rw [← stalk_map_generic_compatibility (ι c) hη (spec_map_subalgebra_condition (Y.exists_chart_for_parameter_fiber c)) (hι.1 c).2.2 q, hinv]
    exact affine_spec_germ_formula _ _ _
  · have h1 := stalk_comap_eq_map (ι c) (homogeneous_ideal_sheaf ι hg) q
    rw [comap_chart_eq_local_polynomial_data hι hη hg c,
      ideal_sheaf_stalk_eq_map_germ (homogeneous_chart_ideal_sheaf Y c hg) ⟨⊤, isAffineOpen_top _⟩ (x := q) trivial,
      homogeneous_chart_ideal_sheaf, Scheme.IdealSheafData.ofIdealTop_ideal] at h1
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      Ideal.map_span, ← Set.range_comp] at h1
    rw [← Ideal.comap_map_of_bijective _ hψ (I := Ideal.span (Set.range _)), Ideal.map_span,
      ← Set.range_comp]
    have hcomp : (((ι c).stalkMap q).hom ∘ fun l => (inv ((ι c).stalkMap q)).hom (algebraic_coordinates_of_basis l)) =
        algebraic_coordinates_of_basis := funext hinv
    rw [hcomp]
    have h2 : Ideal.span (Set.range algebraic_coordinates_of_basis) = Ideal.map ((ι c).stalkMap q).hom
        (ideal_sheaf_stalk (homogeneous_ideal_sheaf ι hg) ((ι c).base q)) := by
      rw [← h1]
      rfl
    rw [h2, Ideal.comap_map_of_bijective _ hψ]

end AffineRatioCover

theorem chart_polynomial_system_bound {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X}
    (hι : chart_morphism_condition Y f η ι) (hη : polynomial_system_point_condition η) {s d : ℕ} (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) : ∃ J : X.IdealSheafData, ∀ (x : X) (c : Fin (Y.M + 1))
      (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber c)), (ι c).base q = x → ∃ e : Fin s → X.presheaf.stalk x,
        (∀ l, stalk_to_generic_field η hη x (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
          ideal_sheaf_stalk J x = Ideal.span (Set.range e) := by
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι.1 b).1
  refine ⟨homogeneous_ideal_sheaf ι hg, fun x c q hx => ?_⟩
  subst hx
  exact exists_stalk_representatives_on_chart hι hη hg c q

end w_arith.Hyperbolic_1.Log_1.SchemePrimeIdeals
