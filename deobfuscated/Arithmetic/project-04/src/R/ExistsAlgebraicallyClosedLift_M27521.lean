import Mathlib
import R.LiftUnique_M92452
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

universe u v

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemeGeometry_7

private theorem eq_span_of_map_iso {R S : CommRingCat.{u}} (φ : R ⟶ S) [IsIso φ]
    (J : Ideal R) (s : S) (h : J.map φ.hom = Ideal.span {s}) :
    J = Ideal.span {(CategoryTheory.inv φ).hom s} := by
  have hcomp : (CategoryTheory.inv φ).hom.comp φ.hom = RingHom.id R := by
    ext x
    simp
  calc J = (J.map φ.hom).map (CategoryTheory.inv φ).hom := by
        rw [Ideal.map_map, hcomp, Ideal.map_id]
    _ = (Ideal.span {s}).map (CategoryTheory.inv φ).hom := by rw [h]
    _ = Ideal.span {(CategoryTheory.inv φ).hom s} := by rw [Ideal.map_span, Set.image_singleton]

private theorem is_iso_app_image {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {W : X.Opens} {V : Y.Opens} (hV : f ''ᵁ W = V) (e : W ≤ f ⁻¹ᵁ V) :
    IsIso (f.appLE V W e) := by
  subst hV
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

private theorem exists_affine_open_subset_2 {X : Scheme.{u}} (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ (V : X.Opens) ≤ W := by
  obtain ⟨sub_mem_iff_valuation_lt, hVs, hxV, hVW⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open
      (show x ∈ (W : Set X) from hx) W.isOpen
  obtain ⟨V, h_loc_14041, rfl⟩ := hVs
  exact ⟨⟨V, h_loc_14041⟩, hxV, fun y hy => hVW hy⟩

theorem ideal_sheaf_condition_3.marked_transform_pullback {X U : Scheme.{u}}
    {I : X.IdealSheafData} (hI : ideal_sheaf_condition_3 I) (f : U ⟶ X) [IsOpenImmersion f] :
    ideal_sheaf_condition_3 (I.comap f) := by
  intro x
  obtain ⟨V, g, hxV, hg, h_loc_3394⟩ := hI (f.base x)
  have polynomial_degree_condition_holds_11 : IsAffineOpen (V : X.Opens) := V.2
  obtain ⟨W, hxW, h_le_5096⟩ := exists_affine_open_subset_2 x (f ⁻¹ᵁ (V : X.Opens)) hxV
  have h_analytic_53 : IsAffineOpen (W : U.Opens) := W.2
  have h_mem_751 : f.base x ∈ (f ''ᵁ (W : U.Opens)) := ⟨x, hxW, rfl⟩
  obtain ⟨r, hr1, rea_104⟩ := polynomial_degree_condition_holds_11.exists_basicOpen_le (⟨f.base x, h_mem_751⟩ : (f ''ᵁ (W : U.Opens))) hxV
  have h_le_4814 : f ⁻¹ᵁ (X.basicOpen r) ≤ (W : U.Opens) := by
    rw [← Scheme.Hom.preimage_image_eq f (W : U.Opens)]
    exact fun y hy => hr1 hy
  have transcendence_basis_scaled_option : U.basicOpen ((f.appLE (V : X.Opens) (W : U.Opens) h_le_5096).hom r)
      = f ⁻¹ᵁ (X.basicOpen r) := by
    rw [show (f.appLE (V : X.Opens) (W : U.Opens) h_le_5096).hom r
          = (U.presheaf.map (homOfLE h_le_5096).op).hom ((f.app (V : X.Opens)).hom r) from rfl,
      Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact inf_eq_right.mpr h_le_4814
  have h_loc_16376 : IsAffineOpen (f ⁻¹ᵁ (X.basicOpen r)) := by
    rw [← transcendence_basis_scaled_option]
    exact h_analytic_53.basicOpen _
  have h_le_7243 : X.basicOpen r ≤ f.opensRange := by
    intro y hy
    obtain ⟨z, _, hz⟩ := hr1 hy
    exact ⟨z, hz⟩
  have h_loc_2541 : f ''ᵁ (f ⁻¹ᵁ (X.basicOpen r)) = X.basicOpen r :=
    (f.image_preimage_eq_opensRange_inf (X.basicOpen r)).trans (inf_eq_right.mpr h_le_7243)
  have : IsIso (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl) :=
    is_iso_app_image f h_loc_2541 le_rfl
  have e1 : (I.ideal V).map (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
      = I.ideal ⟨X.basicOpen r, polynomial_degree_condition_holds_11.basicOpen r⟩ := I.map_ideal_basicOpen V r
  rw [h_loc_3394, Ideal.map_span, Set.image_singleton] at e1
  refine ⟨⟨f ⁻¹ᵁ (X.basicOpen r), h_loc_16376⟩,
    (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl).hom
      ((X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom g), rea_104, ?_, ?_⟩
  · refine iso_preserves_non_zero_divisors
      (asIso (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl)) ?_
    have := polynomial_degree_condition_holds_11.isLocalization_basicOpen r
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) Γ(X, X.basicOpen r) hg
  · have is_unit_of_matrix_base_change := I.comap_ideal_affine f ⟨X.basicOpen r, polynomial_degree_condition_holds_11.basicOpen r⟩
      ⟨f ⁻¹ᵁ (X.basicOpen r), h_loc_16376⟩ le_rfl
    rw [← e1, Ideal.map_span, Set.image_singleton] at is_unit_of_matrix_base_change
    exact is_unit_of_matrix_base_change

theorem ideal_sheaf_condition_3.ideal_morphism_of_open_cover {X : Scheme.{u}} (I : X.IdealSheafData)
    {ι : Type v} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base)
    (h : ∀ i, ideal_sheaf_condition_3 (I.comap (f i))) :
    ideal_sheaf_condition_3 I := by
  intro x
  obtain ⟨i, u, hu⟩ := hcover x
  obtain ⟨W, s, hxW, hs, hWs⟩ := h i u
  have h_analytic_53 : IsAffineOpen (W : (U i).Opens) := W.2
  have h_loc_11180 : IsAffineOpen (f i ''ᵁ (W : (U i).Opens)) := h_analytic_53.image_of_isOpenImmersion (f i)
  have hpre : (f i) ⁻¹ᵁ (f i ''ᵁ (W : (U i).Opens)) = (W : (U i).Opens) :=
    Scheme.Hom.preimage_image_eq (f i) _
  have e : (W : (U i).Opens) ≤ (f i) ⁻¹ᵁ (f i ''ᵁ (W : (U i).Opens)) := hpre.ge
  have : IsIso ((f i).appLE (f i ''ᵁ (W : (U i).Opens)) (W : (U i).Opens) e) :=
    is_iso_app_image (f i) rfl e
  have key := I.comap_ideal_affine (f i) ⟨f i ''ᵁ (W : (U i).Opens), h_loc_11180⟩ W e
  rw [hWs] at key
  refine ⟨⟨f i ''ᵁ (W : (U i).Opens), h_loc_11180⟩,
    (CategoryTheory.inv ((f i).appLE (f i ''ᵁ (W : (U i).Opens)) (W : (U i).Opens) e)).hom s,
    ?_, ?_, ?_⟩
  · exact ⟨u, hxW, hu⟩
  · exact iso_preserves_non_zero_divisors
      (asIso (CategoryTheory.inv
        ((f i).appLE (f i ''ᵁ (W : (U i).Opens)) (W : (U i).Opens) e))) hs
  · exact eq_span_of_map_iso _ _ _ key.symm

theorem ideal_morphism_condition.exists_algebraically_closed_lift {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) (U : X.Opens) :
    ideal_morphism_condition (π ∣_ U) (I.comap U.ι) := by
  have key : ∀ {W : Scheme.{u}} (g : W ⟶ U.toScheme),
      (I.comap U.ι).comap g = I.comap (g ≫ U.ι) := by
    intro W g
    rw [Scheme.IdealSheafData.comap_comp]
  constructor
  · rw [key (π ∣_ U), morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
    exact h.1.marked_transform_pullback (π ⁻¹ᵁ U).ι
  · intro W g hg
    rw [key g] at hg
    obtain ⟨k, hk, hk'⟩ := h.2 W (g ≫ U.ι) hg
    have hrange : Set.range ⇑k.base ⊆ Set.range ⇑(π ⁻¹ᵁ U).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      show π.base (k.base w) ∈ U
      have h1 : (k ≫ π).base w = (g ≫ U.ι).base w := by rw [hk]
      have h2 : π.base (k.base w) = U.ι.base (g.base w) := h1
      rw [h2]
      exact (g.base w).2
    refine ⟨IsOpenImmersion.lift (π ⁻¹ᵁ U).ι k hrange, ?_, ?_⟩
    · show IsOpenImmersion.lift (π ⁻¹ᵁ U).ι k hrange ≫ π ∣_ U = g
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      exact hk
    · intro y hy
      have hy' : y ≫ π ∣_ U = g := hy
      rw [← cancel_mono (π ⁻¹ᵁ U).ι, IsOpenImmersion.lift_fac]
      refine hk' _ ?_
      show (y ≫ (π ⁻¹ᵁ U).ι) ≫ π = g ≫ U.ι
      rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hy']

private theorem exists_pullback_point_1 {W U X : Scheme.{u}} (g : W ⟶ X) (f : U ⟶ X)
    [IsOpenImmersion f] (w : W) (hw : g.base w ∈ Set.range ⇑f.base) :
    ∃ z : ↥(pullback g f), (pullback.fst g f).base z = w := by
  have hrange : Set.range ⇑((g ⁻¹ᵁ f.opensRange).ι ≫ g).base ⊆ Set.range ⇑f.base := by
    rintro _ ⟨v, rfl⟩
    exact v.2
  have hl : IsOpenImmersion.lift f ((g ⁻¹ᵁ f.opensRange).ι ≫ g) hrange ≫ f
      = (g ⁻¹ᵁ f.opensRange).ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hm := pullback.lift_fst (g ⁻¹ᵁ f.opensRange).ι
    (IsOpenImmersion.lift f ((g ⁻¹ᵁ f.opensRange).ι ≫ g) hrange) hl.symm
  refine ⟨(pullback.lift (g ⁻¹ᵁ f.opensRange).ι
    (IsOpenImmersion.lift f ((g ⁻¹ᵁ f.opensRange).ι ≫ g) hrange) hl.symm).base
      ⟨w, show w ∈ g ⁻¹ᵁ f.opensRange from hw⟩, ?_⟩
  have h3 := congrArg (fun t : (g ⁻¹ᵁ f.opensRange).toScheme ⟶ W => t.base
    ⟨w, show w ∈ g ⁻¹ᵁ f.opensRange from hw⟩) hm
  exact h3

private noncomputable def pullback_open_cover_1 {X W : Scheme.{u}} {ι : Type v} (U : ι → Scheme.{u})
    (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base) (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers ι (fun i => pullback g (f i)) (fun i => pullback.fst g (f i))
    (fun w => by
      obtain ⟨i, hi⟩ := hcover (g.base w)
      obtain ⟨z, hz⟩ := exists_pullback_point_1 g (f i) w hi
      exact ⟨i, z, hz⟩)
    (fun i => inferInstance)

private theorem hom_ext_pullback_cover {X W T : Scheme.{u}} {ι : Type v}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base) (g : W ⟶ X) {a b : W ⟶ T}
    (h : ∀ i, pullback.fst g (f i) ≫ a = pullback.fst g (f i) ≫ b) : a = b := by
  refine Scheme.Cover.hom_ext (pullback_open_cover_1 U f hcover g) a b (fun i => ?_)
  exact h i

private theorem glue_pullback_morphisms {X W T : Scheme.{u}} {ι : Type v}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base) (g : W ⟶ X)
    (k : ∀ i, pullback g (f i) ⟶ T)
    (hk : ∀ i j, pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫ k i
        = pullback.snd (pullback.fst g (f i)) (pullback.fst g (f j)) ≫ k j) :
    ∃ φ : W ⟶ T, ∀ i, pullback.fst g (f i) ≫ φ = k i := by
  have hk' : ∀ i j,
      pullback.fst ((pullback_open_cover_1 U f hcover g).f i) ((pullback_open_cover_1 U f hcover g).f j) ≫ k i
        = pullback.snd ((pullback_open_cover_1 U f hcover g).f i)
            ((pullback_open_cover_1 U f hcover g).f j) ≫ k j :=
    fun i j => hk i j
  refine ⟨Scheme.Cover.glueMorphisms (pullback_open_cover_1 U f hcover g) k hk', fun i => ?_⟩
  exact Scheme.Cover.ι_glueMorphisms (pullback_open_cover_1 U f hcover g) k hk' i

private theorem ideal_condition_of_pullback_cover {X X' T : Scheme.{u}} (π : X' ⟶ X)
    (I : X.IdealSheafData)
    {ι : Type v} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base)
    (h : ∀ i, ideal_morphism_condition (pullback.snd π (f i)) (I.comap (f i)))
    {a b : T ⟶ X'} (hab : a ≫ π = b ≫ π) (hc : ideal_sheaf_condition_3 (I.comap (a ≫ π))) :
    a = b := by
  refine hom_ext_pullback_cover U f hcover (a ≫ π) fun i => ?_
  have h_exists_120 : pullback.fst (a ≫ π) (f i) ≫ (a ≫ π) = pullback.snd (a ≫ π) (f i) ≫ f i :=
    pullback.condition
  have ha' : (pullback.fst (a ≫ π) (f i) ≫ a) ≫ π = pullback.snd (a ≫ π) (f i) ≫ f i := by
    rw [Category.assoc]; exact h_exists_120
  have hb' : (pullback.fst (a ≫ π) (f i) ≫ b) ≫ π = pullback.snd (a ≫ π) (f i) ≫ f i := by
    rw [Category.assoc, ← hab]; exact h_exists_120
  have h_loc_9028 : ideal_sheaf_condition_3 ((I.comap (f i)).comap (pullback.snd (a ≫ π) (f i))) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← h_exists_120, Scheme.IdealSheafData.comap_comp]
    exact hc.marked_transform_pullback _
  have hAB := (h i).lift_unique_1 h_loc_9028
    (pullback.lift_snd (pullback.fst (a ≫ π) (f i) ≫ a) (pullback.snd (a ≫ π) (f i)) ha')
    (pullback.lift_snd (pullback.fst (a ≫ π) (f i) ≫ b) (pullback.snd (a ≫ π) (f i)) hb')
  have h1 := pullback.lift_fst (pullback.fst (a ≫ π) (f i) ≫ a) (pullback.snd (a ≫ π) (f i)) ha'
  have h2 := pullback.lift_fst (pullback.fst (a ≫ π) (f i) ≫ b) (pullback.snd (a ≫ π) (f i)) hb'
  rw [← h1, ← h2, hAB]

theorem ideal_morphism_condition.ideal_morphism_of_open_cover {X X' : Scheme.{u}} (π : X' ⟶ X)
    (I : X.IdealSheafData) {ι : Type v} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base)
    (h : ∀ i, ideal_morphism_condition (pullback.snd π (f i)) (I.comap (f i))) :
    ideal_morphism_condition π I := by
  constructor
  · refine ideal_sheaf_condition_3.ideal_morphism_of_open_cover (I.comap π) (fun i => pullback π (f i))
      (fun i => pullback.fst π (f i)) (fun x' => ?_) ?_
    · obtain ⟨i, hi⟩ := hcover (π.base x')
      obtain ⟨z, hz⟩ := exists_pullback_point_1 π (f i) x' hi
      exact ⟨i, z, hz⟩
    · intro i
      have hq : (I.comap π).comap (pullback.fst π (f i))
          = (I.comap (f i)).comap (pullback.snd π (f i)) := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          pullback.condition]
      rw [hq]
      exact (h i).1
  · intro W g hg
    have h_loc_9028 : ∀ i, ideal_sheaf_condition_3 ((I.comap (f i)).comap (pullback.snd g (f i))) := by
      intro i
      have hq : (I.comap (f i)).comap (pullback.snd g (f i))
          = (I.comap g).comap (pullback.fst g (f i)) := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          pullback.condition]
      rw [hq]
      exact hg.marked_transform_pullback _
    choose k val_151 _ using fun i => (h i).2 (pullback g (f i)) (pullback.snd g (f i)) (h_loc_9028 i)
    have h_loc_19952 : ∀ i, k i ≫ pullback.fst π (f i) ≫ π = pullback.fst g (f i) ≫ g := by
      intro i
      rw [pullback.condition, ← Category.assoc, val_151 i, ← pullback.condition]
    have h_loc_1676 : ∀ i j, pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
          (k i ≫ pullback.fst π (f i))
        = pullback.snd (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
          (k j ≫ pullback.fst π (f j)) := by
      intro i j
      refine ideal_condition_of_pullback_cover π I U f hcover h ?_ ?_
      · simp only [Category.assoc]
        rw [h_loc_19952 i, h_loc_19952 j, ← Category.assoc, ← Category.assoc, pullback.condition]
      · have heq : (pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
              (k i ≫ pullback.fst π (f i))) ≫ π
            = (pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
              pullback.fst g (f i)) ≫ g := by
          rw [Category.assoc, Category.assoc, h_loc_19952 i, ← Category.assoc]
        rw [heq, Scheme.IdealSheafData.comap_comp]
        exact hg.marked_transform_pullback _
    obtain ⟨φ, hφ⟩ :=
      glue_pullback_morphisms U f hcover g
        (fun i => k i ≫ pullback.fst π (f i)) h_loc_1676
    have h_loc_16448 : φ ≫ π = g := by
      refine hom_ext_pullback_cover U f hcover g fun i => ?_
      rw [← Category.assoc, hφ i, Category.assoc, h_loc_19952 i]
    refine ⟨φ, h_loc_16448, fun y hy => ?_⟩
    have hy' : y ≫ π = g := hy
    refine ideal_condition_of_pullback_cover π I U f hcover h (by rw [hy', h_loc_16448]) ?_
    rw [hy']
    exact hg

end SchemeGeometry_7
