import Mathlib
import R.ReesConstantLocalization_M20593
import R.AppLeTopEqAppTop_M41228
import R.ReesDegreeOneMem_M25636
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemeGeometry_7

universe u

def base_to_sections_map {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) : A →+* ↥Γ(W, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom

theorem spec_section_pullback {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (r : A) :
    base_to_sections_map g V r =
      (g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) := rfl

theorem base_sections_restrict_1 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) {V V' : W.Opens} (hV : V' ≤ V) (r : A) :
    base_to_sections_map g V' r =
      (W.presheaf.map (homOfLE hV).op).hom (base_to_sections_map g V r) := by
  have is_unit_of_matrix_base_change : W.presheaf.map
        (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
      = W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op ≫
        W.presheaf.map (homOfLE hV).op :=
    W.presheaf.map_comp
      (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op
      (homOfLE hV).op
  have key : g.appLE ⊤ V' (le_top.trans (Scheme.Hom.preimage_top g).ge) =
      g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge) ≫
        W.presheaf.map (homOfLE hV).op := by
    show g.app ⊤ ≫ W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
        = (g.app ⊤ ≫ W.presheaf.map
            (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op) ≫
          W.presheaf.map (homOfLE hV).op
    rw [Category.assoc, ← is_unit_of_matrix_base_change]
  exact congrArg
    (fun φ : Γ(Spec (CommRingCat.of A), (⊤ : (Spec (CommRingCat.of A)).Opens)) ⟶ Γ(W, V') =>
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r)) key

theorem comap_ideal_on_affine_open {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of R)) (V : W.affineOpens) :
    ((ideal_sheaf_of_ideal I).comap g).ideal V = Ideal.map (base_to_sections_map g (V : W.Opens)) I := by
  have h1 := Scheme.IdealSheafData.comap_ideal_affine (ideal_sheaf_of_ideal I) g
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ V
      (le_top.trans (Scheme.Hom.preimage_top g).ge)
  rw [spec_ideal_top_eq_map, Ideal.map_map] at h1
  exact h1

private theorem localization_mk_one_pow {A : Type u} [CommRing A] (S : Submonoid A) (x : A)
    (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap, map_pow]

private theorem rees_constant_localization {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I) (r : R) :
    (blowup_chart_map I a r).val =
      Localization.mk ((rees_degree_zero_equiv I r : ↥(rees_graded_piece I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (rees_degree_one I a))) := by
  rw [rees_localization_membership]
  rfl

theorem exists_chart_denominator {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) :
    ∃ (n : ℕ) (r : R), z * blowup_chart_map I a (a : R) ^ n = blowup_chart_map I a r := by
  obtain ⟨k, hk⟩ := z.den_mem
  obtain ⟨s, hs, hnum⟩ := (mem_rees_graded_piece I z.deg z.num).mp z.num_mem_deg
  have h_loc_8538 : ((z.den : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial k ((a : R) ^ k) := by
    rw [← hk]
    simp [coe_rees_degree_one, Polynomial.monomial_pow]
  by_cases hik : z.deg = k
  · refine ⟨k, s, ?_⟩
    apply HomogeneousLocalization.val_injective
    have key : z.num * ((rees_degree_zero_equiv I (a : R) : ↥(rees_graded_piece I 0)) : ↥(reesAlgebra I)) ^ k
        = z.den * ((rees_degree_zero_equiv I s : ↥(rees_graded_piece I 0)) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      push_cast
      rw [hnum, h_loc_8538, hik, coe_rees_constant, coe_rees_constant,
        ← Polynomial.C_pow, ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, mul_comm]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, rees_constant_localization, localization_mk_one_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simpa using key⟩
  · refine ⟨0, 0, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hak : (a : R) ^ k = 0 := by
      have h0 := (mem_rees_piece_iff I z.deg z.den).mp z.den_mem_deg k (Ne.symm hik)
      rw [h_loc_8538] at h0
      simpa using h0
    have h_loc_14399 : (z.den : ↥(reesAlgebra I)) = 0 := by
      apply Subtype.ext
      rw [h_loc_8538, hak]
      simp
    have h_loc_19071 : (0 : ↥(reesAlgebra I)) ∈ Submonoid.powers (rees_degree_one I a) := ⟨k, hk.trans h_loc_14399⟩
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, rees_constant_localization, localization_mk_one_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨0, h_loc_19071⟩, by simp [h_loc_14399]⟩

def away_to_pullback_sections {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ ideal_scheme I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_chart_morphism I b ''ᵁ ⊤)) :
    HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I b) →+* ↥Γ(W, V) :=
  ((away_iso_chart_sections I b).hom ≫ h.appLE (blowup_chart_morphism I b ''ᵁ ⊤) V hV).hom

theorem away_to_pullback_sections_apply {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ ideal_scheme I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_chart_morphism I b ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I b)) :
    away_to_pullback_sections I h b V hV z =
      (h.appLE (blowup_chart_morphism I b ''ᵁ ⊤) V hV).hom ((away_iso_chart_sections I b).hom.hom z) :=
  rfl

theorem blowup_chart_map_apply {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ ideal_scheme I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_chart_morphism I b ''ᵁ ⊤)) (r : R) :
    away_to_pullback_sections I h b V hV (blowup_chart_map I b r) =
      base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) V r := by
  have key : CommRingCat.ofHom (blowup_chart_map I b) ≫ ((away_iso_chart_sections I b).hom ≫
        h.appLE (blowup_chart_morphism I b ''ᵁ ⊤) V hV)
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (h ≫ SchemeBlowup.ideal_scheme_morphism I).appLE ⊤ V
          (le_top.trans (Scheme.Hom.preimage_top (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ge) := by
    rw [← Category.assoc, blowup_chart_map_comp_sections_iso, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : CommRingCat.of R ⟶ Γ(W, V) => φ.hom r) key

theorem blowup_pullback_ideal_eq_span {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ ideal_scheme I) (a : ↥I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ h ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤)) :
    ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal V =
      Ideal.span
        {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)} := by
  have hfac : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens)
      = RingHom.comp (away_to_pullback_sections I h a (V : W.Opens) hV) (blowup_chart_map I a) := by
    ext r
    exact (blowup_chart_map_apply I h a (V : W.Opens) hV r).symm
  have h2 : Ideal.map (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens)) I
      = Ideal.span
          {away_to_pullback_sections I h a (V : W.Opens) hV (blowup_chart_map I a (a : R))} := by
    rw [hfac, ← Ideal.map_map, map_ideal_eq_span_chart_generator I a, Ideal.map_span, Set.image_singleton]
  rw [comap_ideal_on_affine_open I (h ≫ SchemeBlowup.ideal_scheme_morphism I) V, h2,
    blowup_chart_map_apply I h a (V : W.Opens) hV (a : R)]

private theorem nonzero_divisor_of_span_eq {B : Type u} [CommRing B] {s t : B}
    (hs : s ∈ nonZeroDivisors B)
    (hst : Ideal.span ({s} : Set B) = Ideal.span ({t} : Set B)) :
    t ∈ nonZeroDivisors B := by
  obtain ⟨hs1, det_eq_weight_two_minor⟩ := mem_nonZeroDivisors_iff.mp hs
  have h1 : t ∈ Ideal.span ({s} : Set B) := by
    rw [hst]; exact Ideal.mem_span_singleton_self t
  have h2 : s ∈ Ideal.span ({t} : Set B) := by
    rw [← hst]; exact Ideal.mem_span_singleton_self s
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨v, wed_100⟩ := Ideal.mem_span_singleton'.mp h2
  have h3 : v * (u * s) = s := by rw [hu, wed_100]
  have hss : s * (1 - v * u) = 0 := by linear_combination -h3
  have h4 : (1 : B) - v * u = 0 := hs1 _ hss
  have hvu : v * u = 1 := by linear_combination -h4
  have key : ∀ y : B, t * y = 0 → y = 0 := by
    intro y hy
    have h5 : s * (u * y) = 0 := by linear_combination hy + y * hu
    have abv_100 : u * y = 0 := hs1 _ h5
    linear_combination v * abv_100 - y * hvu
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun y hy => key y (by rw [mul_comm]; exact hy)⟩

private theorem base_ideal_map_restrict {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) {V V' : W.Opens} (hV : V' ≤ V) :
    Ideal.map (base_to_sections_map g V') I
      = Ideal.map (W.presheaf.map (homOfLE hV).op).hom (Ideal.map (base_to_sections_map g V) I) := by
  have e : (W.presheaf.map (homOfLE hV).op).hom.comp (base_to_sections_map g V) = base_to_sections_map g V' :=
    RingHom.ext fun x => (base_sections_restrict_1 g hV x).symm
  rw [Ideal.map_map, e]

private theorem exists_blowup_chart_mem {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(ideal_scheme I)) :
    ∃ c : ↥I, p ∈ (blowup_chart_morphism I c).opensRange := by
  have hcov : (⨆ c : ↥I, (blowup_chart_morphism I c).opensRange) = ⊤ := by
    simp only [blowup_chart_opens_range]
    exact rees_basic_opens_cover I
  have hp : p ∈ (⨆ c : ↥I, (blowup_chart_morphism I c).opensRange) := by
    rw [hcov]; trivial
  simpa using hp

private theorem nonzero_divisor_restrict_basic_open {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r)
    ↥Γ(W, W.basicOpen r) hs

private theorem localization_elem_eq_homogeneous_fraction {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (rees_degree_one_mem I c) (rees_degree_one_mem I a)
      = homogeneous_fraction I c a := by
  apply HomogeneousLocalization.val_injective
  rw [homogeneous_fraction_eq_mk]
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.val_mk, pow_one]

private theorem chart_preimage_basic_open {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c)) :
    blowup_chart_morphism I c ⁻¹ᵁ
        ((ideal_scheme I).basicOpen ((away_iso_chart_sections I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  have e : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c)))).Opens)
      ≤ blowup_chart_morphism I c ⁻¹ᵁ (blowup_chart_morphism I c ''ᵁ ⊤) := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have happ : (blowup_chart_morphism I c).appLE (blowup_chart_morphism I c ''ᵁ ⊤) ⊤ e
      = ((blowup_chart_morphism I c).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]
    rfl
  have hiso : (((blowup_chart_morphism I c).appIso ⊤).hom).hom ((away_iso_chart_sections I c).hom.hom z)
      = (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c)))).inv.hom z := by
    rw [away_iso_chart_sections_apply]
    exact congrArg
      (fun φ : Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c))), ⊤) ⟶
          Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c))), ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c)))).inv.hom z))
      ((blowup_chart_morphism I c).appIso ⊤).inv_hom_id
  have h2 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c)))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c)))).inv.hom z)
      = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c))) z
  have h1 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c)))).basicOpen
        (((blowup_chart_morphism I c).appLE (blowup_chart_morphism I c ''ᵁ ⊤) ⊤ e).hom
          ((away_iso_chart_sections I c).hom.hom z))
      = ⊤ ⊓ blowup_chart_morphism I c ⁻¹ᵁ
          ((ideal_scheme I).basicOpen ((away_iso_chart_sections I c).hom.hom z)) :=
    Scheme.basicOpen_appLE (blowup_chart_morphism I c) ⊤ (blowup_chart_morphism I c ''ᵁ ⊤) e
      ((away_iso_chart_sections I c).hom.hom z)
  rw [happ, hiso, h2, top_inf_eq] at h1
  exact h1.symm

private theorem fraction_open_le_chart_range {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (ideal_scheme I).basicOpen ((away_iso_chart_sections I c).hom.hom (homogeneous_fraction I c a))
      ≤ (blowup_chart_morphism I a).opensRange := by
  have hpre : blowup_chart_morphism I c ⁻¹ᵁ (blowup_chart_morphism I a).opensRange
      = PrimeSpectrum.basicOpen (homogeneous_fraction I c a) := by
    rw [blowup_chart_opens_range, blowup_chart_eq_away, ← localization_elem_eq_homogeneous_fraction I c a]
    exact Proj.awayι_preimage_basicOpen (rees_graded_piece I) (rees_degree_one_mem I c) Nat.one_pos
      (rees_degree_one_mem I a) Nat.one_pos
  intro p hp
  have hsub : (ideal_scheme I).basicOpen ((away_iso_chart_sections I c).hom.hom (homogeneous_fraction I c a))
      ≤ blowup_chart_morphism I c ''ᵁ ⊤ := Scheme.basicOpen_le _ _
  obtain ⟨q, -, hq⟩ := hsub hp
  rw [← hq] at hp
  have rat_norm_inv_two_le_one : q ∈ blowup_chart_morphism I c ⁻¹ᵁ
      ((ideal_scheme I).basicOpen ((away_iso_chart_sections I c).hom.hom (homogeneous_fraction I c a))) := hp
  rw [chart_preimage_basic_open, ← hpre] at rat_norm_inv_two_le_one
  rw [← hq]
  exact rat_norm_inv_two_le_one

private theorem pullback_fraction_basic_open {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ ideal_scheme I) (c : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_chart_morphism I c ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I c)) :
    W.basicOpen (away_to_pullback_sections I h c V hV z)
      = V ⊓ h ⁻¹ᵁ ((ideal_scheme I).basicOpen ((away_iso_chart_sections I c).hom.hom z)) := by
  rw [away_to_pullback_sections_apply]
  exact Scheme.basicOpen_appLE h V (blowup_chart_morphism I c ''ᵁ ⊤) hV
    ((away_iso_chart_sections I c).hom.hom z)

private theorem image_mem_chart_of_fraction_nonvanishing {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ ideal_scheme I) (c a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_chart_morphism I c ''ᵁ ⊤)) {w : ↥W}
    (hw : w ∈ W.basicOpen (away_to_pullback_sections I h c V hV (homogeneous_fraction I c a))) :
    h.base w ∈ (blowup_chart_morphism I a).opensRange := by
  rw [pullback_fraction_basic_open I h c V hV (homogeneous_fraction I c a)] at hw
  have exists_norm_reduction : h.base w ∈
      (ideal_scheme I).basicOpen ((away_iso_chart_sections I c).hom.hom (homogeneous_fraction I c a)) := hw.2
  exact fraction_open_le_chart_range I c a exists_norm_reduction

theorem blowup_chart_local_factorization {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ ideal_scheme I)
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)))
    (w : ↥W) (a : ↥I)
    (hex : ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
      ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal V =
        Ideal.span
          {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)}) :
    h.base w ∈ (blowup_chart_morphism I a).opensRange := by
  obtain ⟨V, hwV, h_arg_13994⟩ := hex
  obtain ⟨c, hc⟩ := exists_blowup_chart_mem I (h.base w)
  obtain ⟨h_arg_6113, g, h_mem_1579, h_mem_1984, h_arg_7163⟩ := h_loc_21380 w
  have h_mem_2109 : w ∈ ((V : W.Opens) ⊓ h ⁻¹ᵁ (blowup_chart_morphism I c ''ᵁ ⊤) : W.Opens) := by
    refine ⟨hwV, ?_⟩
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hc
  obtain ⟨r, h_le_7653, hwr⟩ := h_arg_6113.2.exists_basicOpen_le
    (⟨w, h_mem_2109⟩ : ↥((V : W.Opens) ⊓ h ⁻¹ᵁ (blowup_chart_morphism I c ''ᵁ ⊤) : W.Opens)) h_mem_1579
  have h_loc_15726 : IsAffineOpen (W.basicOpen r) := h_arg_6113.2.basicOpen r
  have h_le_4700 : W.basicOpen r ≤ (V : W.Opens) := le_trans h_le_7653 inf_le_left
  have hVc : W.basicOpen r ≤ h ⁻¹ᵁ (blowup_chart_morphism I c ''ᵁ ⊤) := le_trans h_le_7653 inf_le_right
  have hVU : W.basicOpen r ≤ (h_arg_6113 : W.Opens) := W.basicOpen_le r
  have polynomial_data_16 : Ideal.map (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r)) I
      = Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r) (c : R)} := by
    have e1 := comap_ideal_on_affine_open I (h ≫ SchemeBlowup.ideal_scheme_morphism I)
      (⟨W.basicOpen r, h_loc_15726⟩ : W.affineOpens)
    have e2 := blowup_pullback_ideal_eq_span I h c
      (⟨W.basicOpen r, h_loc_15726⟩ : W.affineOpens) hVc
    exact e1.symm.trans e2
  have h_le_4484 : Ideal.map (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r)) I
      = Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r) (a : R)} := by
    have e1 : Ideal.map (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens)) I
        = Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)} :=
      (comap_ideal_on_affine_open I (h ≫ SchemeBlowup.ideal_scheme_morphism I) V).symm.trans h_arg_13994
    rw [base_ideal_map_restrict I (h ≫ SchemeBlowup.ideal_scheme_morphism I) h_le_4700, e1, Ideal.map_span,
      Set.image_singleton, ← base_sections_restrict_1 (h ≫ SchemeBlowup.ideal_scheme_morphism I) h_le_4700 (a : R)]
  have submodule_norm_bounds : Ideal.map (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r)) I
      = Ideal.span {(W.presheaf.map (homOfLE hVU).op).hom g} := by
    have e1 : Ideal.map (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (h_arg_6113 : W.Opens)) I
        = Ideal.span {g} :=
      (comap_ideal_on_affine_open I (h ≫ SchemeBlowup.ideal_scheme_morphism I) h_arg_6113).symm.trans h_arg_7163
    rw [base_ideal_map_restrict I (h ≫ SchemeBlowup.ideal_scheme_morphism I) hVU, e1, Ideal.map_span,
      Set.image_singleton]
  have h_loc_23223 : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r) (c : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) :=
    nonzero_divisor_of_span_eq (nonzero_divisor_restrict_basic_open h_arg_6113.2 r h_mem_1984 hVU)
      (submodule_norm_bounds.symm.trans polynomial_data_16)
  have hlo_102 : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r) (a : R)
      = away_to_pullback_sections I h c (W.basicOpen r) hVc (homogeneous_fraction I c a) *
        base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r) (c : R) := by
    rw [← blowup_chart_map_apply I h c (W.basicOpen r) hVc (a : R),
      ← blowup_chart_map_apply I h c (W.basicOpen r) hVc (c : R), ← map_mul,
      blowup_chart_map_eq_fraction_mul I c a]
  have hme_104 : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r) (c : R)
      ∈ Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r) (a : R)} := by
    rw [← h_le_4484]
    exact Ideal.mem_map_of_mem _ c.2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hme_104
  have hnz := mem_nonZeroDivisors_iff.mp h_loc_23223
  have h1 : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen r) (c : R) *
      (1 - d * away_to_pullback_sections I h c (W.basicOpen r) hVc (homogeneous_fraction I c a)) = 0 := by
    linear_combination -hd + d * hlo_102
  have h2 : (1 : ↥Γ(W, W.basicOpen r)) -
      d * away_to_pullback_sections I h c (W.basicOpen r) hVc (homogeneous_fraction I c a) = 0 := hnz.1 _ h1
  have hunit : IsUnit (away_to_pullback_sections I h c (W.basicOpen r) hVc (homogeneous_fraction I c a)) :=
    ⟨⟨away_to_pullback_sections I h c (W.basicOpen r) hVc (homogeneous_fraction I c a), d,
      by linear_combination -h2, by linear_combination -h2⟩, rfl⟩
  have hmem : w ∈ W.basicOpen (away_to_pullback_sections I h c (W.basicOpen r) hVc (homogeneous_fraction I c a)) := by
    rw [W.basicOpen_of_isUnit hunit]
    exact hwr
  exact image_mem_chart_of_fraction_nonvanishing I h c a (W.basicOpen r) hVc hmem

private theorem mem_preimage_blowup_chart_iff {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ ideal_scheme I)
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)))
    (a : ↥I) (w : ↥W) :
    w ∈ h ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤) ↔
      ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
        ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal V =
          Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R)} := by
  constructor
  · intro hw
    have hw' : w ∈ ((h ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤) : W.Opens) : Set ↥W) := hw
    obtain ⟨v, wed_100, hwV, h_loc_13353⟩ :=
      (W.isBasis_affineOpens).exists_subset_of_mem_open hw'
        (TopologicalSpace.Opens.isOpen (h ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤)))
    obtain ⟨V, h_loc_14041, rfl⟩ := wed_100
    have hle : ((⟨V, h_loc_14041⟩ : W.affineOpens) : W.Opens)
        ≤ h ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤) := SetLike.coe_subset_coe.mp h_loc_13353
    exact ⟨⟨V, h_loc_14041⟩, hwV, blowup_pullback_ideal_eq_span I h a ⟨V, h_loc_14041⟩ hle⟩
  · intro hex
    have hmem := blowup_chart_local_factorization I h h_loc_21380 w a hex
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hmem

theorem blowup_lifts_agree_on_chart {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ ideal_scheme I)
    (he : h₁ ≫ SchemeBlowup.ideal_scheme_morphism I = h₂ ≫ SchemeBlowup.ideal_scheme_morphism I)
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap (h₁ ≫ SchemeBlowup.ideal_scheme_morphism I)))
    (a : ↥I) :
    h₁ ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤) = h₂ ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤) := by
  have h_loc_17398 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap (h₂ ≫ SchemeBlowup.ideal_scheme_morphism I)) := by
    rw [← he]
    exact h_loc_21380
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro w
  have e1 := mem_preimage_blowup_chart_iff I h₁ h_loc_21380 a w
  have e2 := mem_preimage_blowup_chart_iff I h₂ h_loc_17398 a w
  rw [he] at e1
  exact e1.trans e2.symm

theorem exists_affine_blowup_chart_neighborhood {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ ideal_scheme I)
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)))
    (w : ↥W) :
    ∃ (a : ↥I) (V : W.affineOpens), w ∈ (V : W.Opens) ∧
      (V : W.Opens) ≤ h ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤) ∧
      base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (V : W.Opens) (a : R) ∈
        nonZeroDivisors ↥Γ(W, (V : W.Opens)) := by
  obtain ⟨a, ha⟩ := exists_blowup_chart_mem I (h.base w)
  have h_mem_976 : w ∈ h ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤) := by
    have h1 := ha
    rw [← Scheme.Hom.image_top_eq_opensRange (blowup_chart_morphism I a)] at h1
    exact h1
  obtain ⟨U, c, h_mem_1579, h_loc_23223, h_loc_13933⟩ := h_loc_21380 w
  have h_loc_14748 : IsAffineOpen (U : W.Opens) := U.2
  obtain ⟨t, h_le_5982, hwt⟩ :=
    h_loc_14748.exists_basicOpen_le (V := h ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤)) ⟨w, h_mem_976⟩ h_mem_1579
  have h_le_1062 : w ∈ W.basicOpen t := hwt
  have : IsLocalization.Away t ↥Γ(W, W.basicOpen t) := h_loc_14748.isLocalization_basicOpen t
  have hres : base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen t)
      = RingHom.comp (algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)))
          (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (U : W.Opens)) := by
    ext r
    exact base_sections_restrict_1 (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen_le t) r
  have h_loc_15654 : Ideal.map (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (U : W.Opens)) I
      = Ideal.span {c} := by
    rw [← comap_ideal_on_affine_open I (h ≫ SchemeBlowup.ideal_scheme_morphism I) U]
    exact h_loc_13933
  have h_loc_22504 : Ideal.map (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen t)) I
      = Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c} := by
    rw [hres, ← Ideal.map_map, h_loc_15654, Ideal.map_span, Set.image_singleton]
  have e1 : ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal
        ⟨W.basicOpen t, h_loc_14748.basicOpen t⟩
      = Ideal.map (base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen t)) I :=
    comap_ideal_on_affine_open I (h ≫ SchemeBlowup.ideal_scheme_morphism I) ⟨W.basicOpen t, h_loc_14748.basicOpen t⟩
  have e2 : ((ideal_sheaf_of_ideal I).comap (h ≫ SchemeBlowup.ideal_scheme_morphism I)).ideal
        ⟨W.basicOpen t, h_loc_14748.basicOpen t⟩
      = Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen t) (a : R)} :=
    blowup_pullback_ideal_eq_span I h a ⟨W.basicOpen t, h_loc_14748.basicOpen t⟩ h_le_5982
  have hlo_136 : Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c}
      = Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen t) (a : R)} :=
    h_loc_22504.symm.trans (e1.symm.trans e2)
  have h_mem_378 : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ Ideal.span {base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen t) (a : R)} := by
    rw [← hlo_136]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h_mem_378
  have h_loc_12737 : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers t)
      ↥Γ(W, W.basicOpen t) h_loc_23223
  have h_loc_12439 : d * base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) (W.basicOpen t) (a : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) := by
    rw [hd]
    exact h_loc_12737
  exact ⟨a, ⟨W.basicOpen t, h_loc_14748.basicOpen t⟩, h_le_1062, h_le_5982,
    (mul_mem_nonZeroDivisors.mp h_loc_12439).2⟩

private theorem rees_localization_fraction {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ ideal_scheme I) (a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (rees_graded_piece I) (rees_degree_one I a)) (n : ℕ) (r : R)
    (hnr : z * blowup_chart_map I a (a : R) ^ n = blowup_chart_map I a r) :
    away_to_pullback_sections I h a V hV z * base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) V (a : R) ^ n
      = base_to_sections_map (h ≫ SchemeBlowup.ideal_scheme_morphism I) V r := by
  have ten_101 : away_to_pullback_sections I h a V hV (blowup_chart_map I a (a : R) ^ n)
      = away_to_pullback_sections I h a V hV (blowup_chart_map I a (a : R)) ^ n :=
    map_pow (away_to_pullback_sections I h a V hV) (blowup_chart_map I a (a : R)) n
  have h0 : away_to_pullback_sections I h a V hV (z * blowup_chart_map I a (a : R) ^ n)
      = away_to_pullback_sections I h a V hV (blowup_chart_map I a r) := by rw [hnr]
  rw [map_mul, ten_101, blowup_chart_map_apply, blowup_chart_map_apply] at h0
  exact h0

private def affine_neighborhood_cover {W : Scheme.{u}} (coordinate_span : ↥W → W.Opens)
    (h_loc_11180 : ∀ w : ↥W, IsAffineOpen (coordinate_span w)) (hmem : ∀ w : ↥W, w ∈ coordinate_span w) : W.OpenCover :=
  Scheme.Cover.mkOfCovers ↥W (fun w => Spec Γ(W, coordinate_span w)) (fun w => (h_loc_11180 w).fromSpec)
    (fun x => by
      have hx : x ∈ Set.range ((h_loc_11180 x).fromSpec).base := by
        rw [(h_loc_11180 x).range_fromSpec]
        exact hmem x
      obtain ⟨y, hy⟩ := hx
      exact ⟨x, y, hy⟩)
    (fun w => inferInstance)

private theorem blowup_lifts_agree_on_open {R : Type u} [CommRing R] {I : Ideal R}
    {W : Scheme.{u}} (h₁ h₂ : W ⟶ ideal_scheme I)
    (he : h₁ ≫ SchemeBlowup.ideal_scheme_morphism I = h₂ ≫ SchemeBlowup.ideal_scheme_morphism I)
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap (h₁ ≫ SchemeBlowup.ideal_scheme_morphism I)))
    (a : ↥I) (V : W.Opens) (h_loc_11180 : IsAffineOpen V)
    (hle : V ≤ h₁ ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤))
    (hnzd : base_to_sections_map (h₁ ≫ SchemeBlowup.ideal_scheme_morphism I) V (a : R) ∈
      nonZeroDivisors ↥Γ(W, V)) :
    h_loc_11180.fromSpec ≫ h₁ = h_loc_11180.fromSpec ≫ h₂ := by
  have hle₂ : V ≤ h₂ ⁻¹ᵁ (blowup_chart_morphism I a ''ᵁ ⊤) := by
    rw [← blowup_lifts_agree_on_chart h₁ h₂ he h_loc_21380 a]
    exact hle
  have h_loc_2739 : IsAffineOpen (blowup_chart_morphism I a ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion (blowup_chart_morphism I a)
  have hcp : away_to_pullback_sections I h₁ a V hle = away_to_pullback_sections I h₂ a V hle₂ := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, r, hnr⟩ := exists_chart_denominator I a z
    have shifted_commutator_sandwich_eq_zero := rees_localization_fraction I h₁ a V hle z n r hnr
    have mul_106 := rees_localization_fraction I h₂ a V hle₂ z n r hnr
    rw [← he] at mul_106
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem hnzd n)).mp (shifted_commutator_sandwich_eq_zero.trans mul_106.symm)
  have h_loc_13633 : (away_iso_chart_sections I a).hom ≫ h₁.appLE (blowup_chart_morphism I a ''ᵁ ⊤) V hle
      = (away_iso_chart_sections I a).hom ≫ h₂.appLE (blowup_chart_morphism I a ''ᵁ ⊤) V hle₂ :=
    CommRingCat.hom_ext hcp
  have happ : h₁.appLE (blowup_chart_morphism I a ''ᵁ ⊤) V hle
      = h₂.appLE (blowup_chart_morphism I a ''ᵁ ⊤) V hle₂ := by
    calc h₁.appLE (blowup_chart_morphism I a ''ᵁ ⊤) V hle
        = (away_iso_chart_sections I a).inv ≫ (away_iso_chart_sections I a).hom ≫
            h₁.appLE (blowup_chart_morphism I a ''ᵁ ⊤) V hle := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (away_iso_chart_sections I a).inv ≫ (away_iso_chart_sections I a).hom ≫
            h₂.appLE (blowup_chart_morphism I a ''ᵁ ⊤) V hle₂ := by rw [h_loc_13633]
      _ = h₂.appLE (blowup_chart_morphism I a ''ᵁ ⊤) V hle₂ := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have E₁ := IsAffineOpen.SpecMap_appLE_fromSpec h₁ h_loc_2739 h_loc_11180 hle
  have E₂ := IsAffineOpen.SpecMap_appLE_fromSpec h₂ h_loc_2739 h_loc_11180 hle₂
  rw [← E₁, ← E₂, happ]

theorem blowup_lift_unique {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ ideal_scheme I)
    (he : h₁ ≫ SchemeBlowup.ideal_scheme_morphism I = h₂ ≫ SchemeBlowup.ideal_scheme_morphism I)
    (h_loc_21380 : ideal_sheaf_condition_3 ((ideal_sheaf_of_ideal I).comap (h₁ ≫ SchemeBlowup.ideal_scheme_morphism I))) :
    h₁ = h₂ := by
  classical
  choose directional_valuation_bounds coordinate_span hmem hle hnzd using exists_affine_blowup_chart_neighborhood I h₁ h_loc_21380
  refine (affine_neighborhood_cover (fun w => (coordinate_span w : W.Opens)) (fun w => (coordinate_span w).2) hmem).hom_ext
    h₁ h₂ fun w => ?_
  exact blowup_lifts_agree_on_open h₁ h₂ he h_loc_21380 (directional_valuation_bounds w) ((coordinate_span w : W.Opens)) (coordinate_span w).2
    (hle w) (hnzd w)

end SchemeGeometry_7
