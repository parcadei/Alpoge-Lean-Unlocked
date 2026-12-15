import Mathlib
import R.ReesConstantLocalization_M20593
import R.LiftUnique_M92452
import R.AppLeTopEqAppTop_M41228
import R.AlgebraMapReesEval_M29529
import R.ExistsAlgebraicallyClosedLift_M27521
import R.BlowupChartMapApply_M92275
import R.StableUnderBaseChangedEndomorphism_M27649

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

universe u

private theorem exists_finite_ideal_expansion {R A : Type u} [CommRing R] [CommRing A]
    (I : Ideal R) (φ : R →+* A) (s : A) (is_unit_of_matrix_base_change : Ideal.map φ I = Ideal.span {s})
    (hs : s ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (a : Fin n → ↥I) (c d : Fin n → A),
      (∀ i, φ (a i : R) = d i * s) ∧ ∑ i, c i * d i = 1 := by
  have h_mem_2222 : s ∈ Ideal.map φ I := by
    rw [is_unit_of_matrix_base_change]; exact Ideal.subset_span rfl
  rw [← Ideal.span_eq I, Ideal.map_span] at h_mem_2222
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.mp h_mem_2222
  choose a ha hφa using fun i => (gg i).2
  have h_exists_99 : ∀ i, ∃ e : A, φ (a i) = e * s := by
    intro i
    have hmem : φ (a i) ∈ Ideal.span {s} := by
      rw [← is_unit_of_matrix_base_change]
      exact Ideal.mem_map_of_mem _ (ha i)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨e, he.symm⟩
  choose d h_diff_20 using h_exists_99
  refine ⟨n, fun i => ⟨a i, ha i⟩, c, d, fun i => h_diff_20 i, ?_⟩
  have hss : (∑ i, c i * d i) * s = s := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hφa i, h_diff_20 i, mul_assoc]
  have h1 : ((∑ i, c i * d i) - 1) * s = 0 := by
    rw [sub_mul, hss, one_mul, sub_self]
  have h2 := mem_nonZeroDivisors_iff_right.mp hs _ h1
  linear_combination h2

private theorem exists_basic_open_of_unit_sum {X : Scheme.{u}} {V : X.Opens} {n : ℕ}
    (c d : Fin n → ↥Γ(X, V)) (hsum : ∑ i, c i * d i = 1) (w : ↥X) (hw : w ∈ V) :
    ∃ i, w ∈ X.basicOpen (d i) := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i, (X.presheaf.germ V w hw).hom (d i)
      ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    intro i
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hcon i ((X.mem_basicOpen (d i) w hw).mpr hu)
  have h1 : (1 : ↥(X.presheaf.stalk w)) ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk w) := by
    have bounded_field_representation_one : (X.presheaf.germ V w hw).hom (1 : ↥Γ(X, V)) = 1 := map_one _
    rw [← bounded_field_representation_one, ← hsum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hmem i)
  exact (IsLocalRing.maximalIdeal.isMaximal ↥(X.presheaf.stalk w)).ne_top
    ((Ideal.eq_top_iff_one _).mpr h1)

private theorem app_le_top_eq_app_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) : f.appLE ⊤ ⊤ h = f.appTop := by
  have h2 : X.presheaf.map (homOfLE h).op = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  simp only [Scheme.Hom.appLE, h2]
  rfl

private theorem comp_app_le {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (V' : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : V' ≤ f ⁻¹ᵁ V)
    (e : V' ≤ (f ≫ g) ⁻¹ᵁ U) :
    (f ≫ g).appLE U V' e = g.appLE U V e₁ ≫ f.appLE V V' e₂ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem is_iso_open_inclusion_app_le {W : Scheme.{u}} (U : W.Opens)
    (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) : IsIso (U.ι.appLE U ⊤ hle) := by
  have h1 : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  have h2 : U.ι.appLE U ⊤ hle
      = W.presheaf.map (eqToHom h1).op ≫ (U.ι.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rw [h2, eqToHom_op, eqToHom_map]
  infer_instance

private theorem open_inclusion_comp_app_top {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) (hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U)
    (hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens)) :
    (U.ι ≫ g).appTop = g.appLE ⊤ U hle' ≫ U.ι.appLE U ⊤ hle := by
  rw [← app_le_top_eq_app_top (U.ι ≫ g) (by simp)]
  exact comp_app_le U.ι g ⊤ U ⊤ hle' hle (by simp)

private theorem restricted_base_map_apply {R : Type u} [CommRing R] {W : Scheme.{u}} (U : W.Opens)
    (g : W ⟶ Spec (CommRingCat.of R)) :
    ∃ e : Γ(W, U) ≅ Γ(U.toScheme, ⊤),
      ∀ r : R, spec_global_sections_map (U.ι ≫ g) r
        = (CommRingCat.Hom.hom e.hom) (base_to_sections_map g U r) := by
  have hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  have hle' : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have := is_iso_open_inclusion_app_le U hle
  refine ⟨asIso (U.ι.appLE U ⊤ hle), fun r => ?_⟩
  have hcomp := open_inclusion_comp_app_top U g hle hle'
  simp only [spec_ring_map_eq, hcomp, asIso_hom, CommRingCat.hom_comp, RingHom.comp_apply,
    spec_section_pullback]

theorem exists_local_blowup_lift {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap g)) (w : ↥W) :
    ∃ (U : W.Opens) (_ : w ∈ U) (h : U.toScheme ⟶ ideal_scheme I),
      h ≫ SchemeBlowup.ideal_scheme_morphism I = U.ι ≫ g := by
  obtain ⟨V, s, hwV, hs, hlo_136⟩ := h_loc_21380 w
  have is_unit_of_matrix_base_change : Ideal.map (base_to_sections_map g (V : W.Opens)) I = Ideal.span {s} :=
    (comap_ideal_on_affine_open I g V).symm.trans hlo_136
  obtain ⟨n, a, c, d, hd, hsum⟩ :=
    exists_finite_ideal_expansion I (base_to_sections_map g (V : W.Opens)) s is_unit_of_matrix_base_change hs
  obtain ⟨i, hi⟩ := exists_basic_open_of_unit_sum c d hsum w hwV
  have h_loc_20694 : IsLocalization.Away (d i) ↥Γ(W, W.basicOpen (d i)) :=
    V.2.isLocalization_basicOpen (d i)
  have hUV : W.basicOpen (d i) ≤ (V : W.Opens) := W.basicOpen_le (d i)
  have : IsAffine (W.basicOpen (d i)).toScheme := V.2.basicOpen (d i)
  have hunit : IsUnit ((W.presheaf.map (homOfLE hUV).op).hom (d i)) :=
    IsLocalization.map_units (M := Submonoid.powers (d i)) _ ⟨d i, Submonoid.mem_powers _⟩
  have hrs : (W.presheaf.map (homOfLE hUV).op).hom s
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (d i)) _ hs
  have hres : ∀ r : R, base_to_sections_map g (W.basicOpen (d i)) r
      = (W.presheaf.map (homOfLE hUV).op).hom (base_to_sections_map g (V : W.Opens) r) :=
    fun r => base_sections_restrict_1 g hUV r
  have hcomp : base_to_sections_map g (W.basicOpen (d i))
      = (W.presheaf.map (homOfLE hUV).op).hom.comp (base_to_sections_map g (V : W.Opens)) :=
    RingHom.ext hres
  have h_loc_8558 : Ideal.map (base_to_sections_map g (W.basicOpen (d i))) I
      = Ideal.span {base_to_sections_map g (W.basicOpen (d i)) (a i : R)} := by
    have h1 : Ideal.map (base_to_sections_map g (W.basicOpen (d i))) I
        = Ideal.span {(W.presheaf.map (homOfLE hUV).op).hom (d i)
            * (W.presheaf.map (homOfLE hUV).op).hom s} := by
      rw [hcomp, ← Ideal.map_map, is_unit_of_matrix_base_change, Ideal.map_span, Set.image_singleton]
      exact (Ideal.span_singleton_mul_left_unit hunit _).symm
    rw [h1, hres (a i : R), hd i, map_mul]
  have h_loc_20645 : base_to_sections_map g (W.basicOpen (d i)) (a i : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen (d i)) := by
    rw [hres, hd i, map_mul]
    exact mul_mem hunit.mem_nonZeroDivisors hrs
  obtain ⟨e, he⟩ := restricted_base_map_apply (W.basicOpen (d i)) g
  have h_loc_18392 : Ideal.map (spec_global_sections_map ((W.basicOpen (d i)).ι ≫ g)) I
      = Ideal.span {spec_global_sections_map ((W.basicOpen (d i)).ι ≫ g) (a i : R)} := by
    have e1 : Ideal.map (spec_global_sections_map ((W.basicOpen (d i)).ι ≫ g)) I
        = Ideal.map (CommRingCat.Hom.hom e.hom)
            (Ideal.map (base_to_sections_map g (W.basicOpen (d i))) I) := by
      rw [Ideal.map_map]
      exact congrArg (fun ϕ => Ideal.map ϕ I) (RingHom.ext he)
    rw [e1, h_loc_8558, Ideal.map_span, Set.image_singleton, he]
  have h_loc_8948 : spec_global_sections_map ((W.basicOpen (d i)).ι ≫ g) (a i : R)
      ∈ nonZeroDivisors ↥Γ((W.basicOpen (d i)).toScheme, ⊤) := by
    rw [he]
    exact iso_preserves_non_zero_divisors e h_loc_20645
  obtain ⟨h, hh, -⟩ :=
    exists_chart_lift_of_non_zero_divisor I ((W.basicOpen (d i)).ι ≫ g) (a i) h_loc_18392 h_loc_8948
  exact ⟨W.basicOpen (d i), hi, h, hh⟩

private def open_cover_of_neighborhoods {W : Scheme.{u}} (U : ↥W → W.Opens) (hU : ∀ w, w ∈ U w) :
    W.OpenCover :=
  Scheme.Cover.mkOfCovers (↥W) (fun w => (U w).toScheme) (fun w => (U w).ι)
    (fun x => ⟨x, ⟨x, hU x⟩, rfl⟩)

theorem exists_blowup_lift {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap g)) :
    ∃ h : W ⟶ ideal_scheme I, h ≫ SchemeBlowup.ideal_scheme_morphism I = g := by
  choose U hU h hh using fun w => exists_local_blowup_lift I g h_loc_21380 w
  have h_loc_2985 : ∀ x y : ↥W,
      Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x
        = Limits.pullback.snd ((U x).ι) ((U y).ι) ≫ h y := by
    intro x y
    refine blowup_lift_unique _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hh x, hh y, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition]
    · have h1 : (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x) ≫ SchemeBlowup.ideal_scheme_morphism I
          = (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g := by
        rw [Category.assoc, hh x, ← Category.assoc]
      have h2 : (ideal_sheaf_of_ideal I).comap
            ((Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g)
          = ((ideal_sheaf_of_ideal I).comap g).comap
              (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) := by
        simp [Scheme.IdealSheafData.comap_comp]
      rw [h1, h2]
      exact ideal_sheaf_condition_3.marked_transform_pullback h_loc_21380 _
  refine ⟨(open_cover_of_neighborhoods U hU).glueMorphisms h (fun x y => h_loc_2985 x y), ?_⟩
  refine (open_cover_of_neighborhoods U hU).hom_ext _ _ fun x => ?_
  rw [← Category.assoc, (open_cover_of_neighborhoods U hU).ι_glueMorphisms h (fun x y => h_loc_2985 x y) x]
  exact hh x

theorem affine_blowup_condition {R : Type u} [CommRing R] (I : Ideal R) :
    ideal_morphism_condition (SchemeBlowup.ideal_scheme_morphism I) (ideal_sheaf_of_ideal I) := by
  refine And.intro (blowup_comap_ideal_condition I) ?_
  intro W g hg
  obtain ⟨h, hh⟩ := exists_blowup_lift I g hg
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine blowup_lift_unique h' h (by rw [hh', hh]) ?_
  rw [hh']
  exact hg

end SchemeGeometry_7
