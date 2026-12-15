import Mathlib
import R.SchemeResolutionProperty_M25534
import R.EtaleLocalizationProperty_M92840
import R.RestrictCoordinateIdeal_M86799
import R.GermMemMaximalIdealIff_M28118
import R.CoordinateImageEqAlgebraMap_M14291
import R.ExistsGeometricBoundOfGenerators_M86160
import R.AppTopCompApply_M67315
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.MemBasicOpenIffNotMemPrime_M04562
import R.IsNoetherianOfAffineSections_M62918
import R.MemSupportComapOfMemSupport_M17658
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem top_ideal_apply {X : Scheme.{u}} (U : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal U = ⊤ := by simp

private theorem comap_mul_ideal_apply {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ g ⁻¹ᵁ (U : Y.Opens)) (I J : Y.IdealSheafData) :
    ((I * J).comap g).ideal V = (I.comap g).ideal V * (J.comap g).ideal V := by
  rw [Scheme.IdealSheafData.comap_ideal_affine (I * J) g U V e,
    Scheme.IdealSheafData.comap_ideal_affine I g U V e,
    Scheme.IdealSheafData.comap_ideal_affine J g U V e,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem top_le_preimage_open_inclusion {Y : Scheme.{u}} (V : Y.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (Opens.map V.ι.base).obj V := by
  intro x _
  exact x.2

private theorem open_immersion_app_le_top {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V) = V.topIso.inv := by
  simp
  rfl

private theorem open_inclusion_app_bijective {Y : Scheme.{u}} (V : Y.Opens) :
    Function.Injective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V))) ∧
      Function.Surjective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V))) := by
  rw [open_immersion_app_le_top]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem ideal_eq_top_of_restrict_eq_top {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : restrict_ideal_sheaf D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have key := Scheme.IdealSheafData.comap_ideal_affine D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_open_inclusion V)
  rw [← restrict_ideal_sheaf_eq_comap_1, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have grading_compatibility_of_conjugation : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V)))
      (D.ideal ⟨V, hV⟩) = ⊤ := key.symm
  have hbij := open_inclusion_app_bijective V
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V)))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion V)))
        (D.ideal ⟨V, hV⟩)) = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact hbij
  rw [grading_compatibility_of_conjugation, Ideal.comap_top] at hcomap
  exact hcomap.symm

private theorem coordinate_image_eq_chart_generator {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p V m) (j : Fin m) :
    @coordinate_image_1 k _ m Γ(X, V) _ c.algebra j = c.exists_geometric_bound_of_generators j := by
  rw [coordinate_image_eq_algebra_map, c.chart_algebra_map_eq, c.chart_eval_variable]

private theorem app_top_hom_of_le_comp_top_iso {X : Scheme.{u}} {V V' : X.Opens} (h : V' ≤ V) :
    Scheme.Hom.appTop (X.homOfLE h) ≫ V'.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  simp
  exact (X.presheaf.map_comp _ _).symm.trans
    ((AlgebraicGeometry.Scheme.presheaf_map_congr_2 _ _ _).trans (X.presheaf.map_comp _ _))

private theorem restrict_mem_point_prime {X : Scheme.{u}} {V V' : X.Opens}
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V) (x : ↥X)
    (hxV : x ∈ V) (h_mem_206 : x ∈ V') (s : Γ(X, V))
    (hs : s ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom s ∈ (hV'.primeIdealOf ⟨x, h_mem_206⟩).asIdeal := by
  have hres : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ V' x h_mem_206
      = X.presheaf.germ V x hxV := X.presheaf.germ_res (homOfLE hle) x h_mem_206
  have h_loc_18476 := congrArg
    (fun φ : Γ(X, V) ⟶ X.presheaf.stalk x => CommRingCat.Hom.hom φ s) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h_loc_18476
  have h1 : X.presheaf.germ V x hxV s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (germ_mem_maximal_ideal_iff hV x hxV s).mpr hs
  refine (germ_mem_maximal_ideal_iff hV' x h_mem_206 _).mp ?_
  show (X.presheaf.germ V' x h_mem_206).hom ((X.presheaf.map (homOfLE hle).op).hom s) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  rw [h_loc_18476]
  exact h1

private theorem etale_chart_restriction_1 {Y W : Scheme.{u}} {k : Type u}
    [Field k] {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ W) (U : W.affineOpens) {V : Y.Opens}
    (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ (U : W.Opens)) {n : ℕ} (c : EtaleCoordinateChart self_adjoint_lie_projection_reindex V n) :
    ∀ (F : List W.IdealSheafData) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ h : i < F.length, γ i = none → restrict_ideal_sheaf ((F[i]'h).comap g) V = ⊤) →
      (∀ i, ∀ h : i < F.length, ∀ j, γ i = some j →
        restrict_ideal_sheaf ((F[i]'h).comap g) V = c.coordinate_stratum_ideal_1 {j}) →
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') →
      ∃ J : Finset (Fin n),
        (∀ j ∈ J, ∃ i, ∃ _ : i < F.length, γ i = some j) ∧
        (F.prod.comap g).ideal ⟨V, hV⟩ = Ideal.span {∏ j ∈ J, c.exists_geometric_bound_of_generators j} := by
  intro F
  induction F with
  | nil =>
      intro γ _ _ _
      refine ⟨∅, by simp, ?_⟩
      have h1 : (([] : List W.IdealSheafData).prod).comap g = (⊤ : Y.IdealSheafData) := by
        rw [nil_prod_eq_top]
        simp
      rw [h1, Finset.prod_empty, Ideal.span_singleton_one]
      exact top_ideal_apply _
  | cons D F ih =>
      intro γ hnone hsome hinj
      have hlen : ∀ i, i < F.length → i + 1 < (D :: F).length := by
        intro i hi
        simp only [List.length_cons]
        omega
      have hD0 : (0 : ℕ) < (D :: F).length := by
        simp only [List.length_cons]
        omega
      obtain ⟨J', h_arg_2018, hJ'⟩ := ih (fun i => γ (i + 1))
        (fun i h hg => hnone (i + 1) (hlen i h) hg)
        (fun i h j hg => hsome (i + 1) (hlen i h) j hg)
        (fun i i' hi hi' j h1 h2 => by
          have h3 := hinj (i + 1) (i' + 1) (hlen i hi) (hlen i' hi') j h1 h2
          omega)
      have height_bound_prod : ((D :: F).prod.comap g).ideal ⟨V, hV⟩
          = (D.comap g).ideal ⟨V, hV⟩ * ((F.prod).comap g).ideal ⟨V, hV⟩ := by
        rw [ideal_prod_cons]
        exact comap_mul_ideal_apply g U ⟨V, hV⟩ e D F.prod
      cases h_ne_zero_669 : γ 0 with
      | none =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = ⊤ :=
            ideal_eq_top_of_restrict_eq_top _ hV (hnone 0 hD0 h_ne_zero_669)
          refine ⟨J', ?_, ?_⟩
          · intro j hj
            obtain ⟨i, hi, h_loc_4694⟩ := h_arg_2018 j hj
            exact ⟨i + 1, hlen i hi, h_loc_4694⟩
          · rw [height_bound_prod, hD, hJ', Ideal.top_mul]
      | some eventually_eq_of_equal_invariants =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = Ideal.span {c.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants} := by
            have h2 := EtaleCoordinateChart.ideal_eq_span_coordinates c hV (D.comap g) {eventually_eq_of_equal_invariants}
              (hsome 0 hD0 eventually_eq_of_equal_invariants h_ne_zero_669)
            rw [Finset.coe_singleton, Set.image_singleton] at h2
            exact h2
          have hj0 : eventually_eq_of_equal_invariants ∉ J' := by
            intro h_arg_9003
            obtain ⟨i, hi, h_loc_4694⟩ := h_arg_2018 eventually_eq_of_equal_invariants h_arg_9003
            have h3 := hinj 0 (i + 1) hD0 (hlen i hi) eventually_eq_of_equal_invariants h_ne_zero_669 h_loc_4694
            omega
          refine ⟨insert eventually_eq_of_equal_invariants J', ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact ⟨0, hD0, h_ne_zero_669⟩
            · obtain ⟨i, hi, h_loc_4694⟩ := h_arg_2018 j hj'
              exact ⟨i + 1, hlen i hi, h_loc_4694⟩
          · rw [height_bound_prod, hD, hJ', Ideal.span_singleton_mul_span_singleton,
              Finset.prod_insert hj0]

theorem scheme_ideal_sheaf_criterion : scheme_specialization_condition.{u} := by
  intro k _ W p _ E Z hE int_109 T h_arg_7057 hcomp y
  have h_loc_17038 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_of_boundary_resolution Z E int_109
  have h_loc_20336 : AlgebraicGeometry.Smooth (T.ι ≫ (Z.subschemeι ≫ p)) := inferInstance
  obtain ⟨V, hV, hyV, n, c, γ, hγ, h_loc_23312, hmem⟩ :=
    clopen_boundary_compatibility p E hE Z int_109 T h_arg_7057 hcomp y
  obtain ⟨U, hyU, hU⟩ : ∃ U : W.Opens, (T.ι ≫ Z.subschemeι).base y ∈ U ∧ IsAffineOpen U := by
    obtain ⟨U, h_mem_1572, hxU, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)
        (show (T.ι ≫ Z.subschemeι).base y ∈ (⊤ : W.Opens) from trivial)
    exact ⟨U, hxU, h_mem_1572⟩
  have h_mem_349 : y ∈ (V ⊓ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U : (T.toScheme).Opens) := ⟨hyV, hyU⟩
  obtain ⟨fs, h_le_7658, hyf⟩ := hV.exists_basicOpen_le ⟨y, h_mem_349⟩ hyV
  obtain ⟨V', hV', h_le_4693, h_le_6060, h_mem_1987⟩ :
      ∃ V' : (T.toScheme).Opens, IsAffineOpen V' ∧ V' ≤ V ∧
        V' ≤ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U ∧ y ∈ V' :=
    ⟨T.toScheme.basicOpen fs, hV.basicOpen fs, le_trans h_le_7658 inf_le_left,
      le_trans h_le_7658 inf_le_right, hyf⟩
  have hγ' : ∀ i, ∀ h : i < E.length,
      (γ i = none → restrict_ideal_sheaf ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V' = ⊤) ∧
      (∀ j, γ i = some j →
        restrict_ideal_sheaf ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V'
          = (c.exists_algebraically_closed_lift h_le_4693).coordinate_stratum_ideal_1 {j}) := by
    intro i h
    refine ⟨fun hg => restrict_eq_top_of_le _ h_le_4693 ((hγ i h).1 hg), fun j hg => ?_⟩
    exact restrict_coordinate_ideal h_le_4693 c _ {j} ((hγ i h).2 j hg)
  obtain ⟨J₀, h_arg_11870, hJ₀⟩ :=
    etale_chart_restriction_1 (T.ι ≫ Z.subschemeι) ⟨U, hU⟩ hV' h_le_6060
      (c.exists_algebraically_closed_lift h_le_4693) E γ (fun i h => (hγ' i h).1) (fun i h => (hγ' i h).2) h_loc_23312
  have h_mem_833 : ∀ j ∈ J₀,
      (c.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators j ∈ (hV'.primeIdealOf ⟨y, h_mem_1987⟩).asIdeal := by
    intro j hj
    obtain ⟨i, hi, h_loc_4694⟩ := h_arg_11870 j hj
    rw [SchemeGeometry_7.EtaleCoordinateChart.restricted_chart_coordinate_1 c h_le_4693 j]
    exact restrict_mem_point_prime hV hV' h_le_4693 y hyV h_mem_1987 (c.exists_geometric_bound_of_generators j) (hmem i hi j h_loc_4694)
  have h_loc_2996 : Nontrivial ↥(T.toScheme.presheaf.obj (op V')) := by
    rcases subsingleton_or_nontrivial ↥(T.toScheme.presheaf.obj (op V')) with hs | hs
    · exfalso
      refine (hV'.primeIdealOf ⟨y, h_mem_1987⟩).isPrime.ne_top ?_
      rw [Ideal.eq_top_iff_one]
      have hlo_156 : (1 : ↥(T.toScheme.presheaf.obj (op V'))) = 0 := @Subsingleton.elim _ hs 1 0
      rw [hlo_156]
      exact Submodule.zero_mem _
    · exact hs
  have h_inj_175 : Function.Injective (c.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators := by
    have h := @coordinate_image_injective k _ n ↥(T.toScheme.presheaf.obj (op V')) _
      (c.exists_algebraically_closed_lift h_le_4693).algebra ((c.exists_algebraically_closed_lift h_le_4693).chart_algebra_etale hV') h_loc_2996
    intro a b hab
    refine h ?_
    simp only [coordinate_image_eq_chart_generator]
    exact hab
  have h_loc_1568 := @squarefree_coordinate_product_radical k _ n
    ↥(T.toScheme.presheaf.obj (op V')) _ (c.exists_algebraically_closed_lift h_le_4693).algebra
    ((c.exists_algebraically_closed_lift h_le_4693).chart_algebra_etale hV') J₀
  simp only [coordinate_image_eq_chart_generator] at h_loc_1568
  obtain ⟨N, f, h_arg_10348, h_mem_1463⟩ :=
    exists_finite_generator_family hV' (c.exists_algebraically_closed_lift h_le_4693) y h_mem_1987
      J₀ h_mem_833
  choose ι hι using h_arg_10348
  have h_inj_109 : ∀ a ∈ J₀.attach, ∀ b ∈ J₀.attach,
      (fun j : { x // x ∈ J₀ } => ι j.1 j.2) a = (fun j : { x // x ∈ J₀ } => ι j.1 j.2) b →
        a = b := by
    intro a _ b _ hab
    have h1 : (c.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators a.1 = (c.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators b.1 := by
      rw [← hι a.1 a.2, ← hι b.1 b.2]
      exact congrArg f hab
    exact Subtype.ext (h_inj_175 h1)
  have h_loc_901 : (∏ i ∈ J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), f i)
      = ∏ j ∈ J₀, (c.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators j := by
    rw [Finset.prod_image h_inj_109, ← Finset.prod_attach J₀ (fun j => (c.exists_algebraically_closed_lift h_le_4693).exists_geometric_bound_of_generators j)]
    exact Finset.prod_congr rfl fun j _ => hι j.1 j.2
  refine ⟨regular_stalk_of_smooth (T.ι ≫ (Z.subschemeι ≫ p)) y,
    ⟨V', hV'⟩, h_mem_1987, N, f, J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), h_mem_1463, ?_⟩
  rw [Scheme.IdealSheafData.radical_ideal, hJ₀, h_loc_1568.radical, h_loc_901]

end SchemeGeometry_7

end
