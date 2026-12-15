import Mathlib
import R.LiftUnique_M92452
import R.IdealSheafPullbackEqComap_M66304
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemeGeometry_7

variable {Y : Scheme.{u}}

private theorem mul_ideal_affine {Y' : Scheme.{u}} (F G : Y'.IdealSheafData)
    (U : Y'.affineOpens) : (F * G).ideal U = F.ideal U * G.ideal U := rfl

private theorem ideal_pow_1 {Y' : Scheme.{u}} (F : Y'.IdealSheafData) (n : ℕ)
    (U : Y'.affineOpens) : (F ^ n).ideal U = F.ideal U ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, mul_ideal_affine, ih]

theorem ideal_sheaf_condition_3.pow {F : Y.IdealSheafData} (hF : ideal_sheaf_condition_3 F) (n : ℕ) :
    ideal_sheaf_condition_3 (F ^ n) := by
  unfold ideal_sheaf_condition_3 at hF ⊢
  intro x
  obtain ⟨U, f, hxU, hf, h_loc_24323⟩ := hF x
  refine ⟨U, f ^ n, hxU, pow_mem hf n, ?_⟩
  rw [ideal_pow_1, h_loc_24323, Ideal.span_singleton_pow]

private theorem le_of_affine_ideal_le {Y : Scheme.{u}} {I J : Y.IdealSheafData}
    (H : ∀ U : Y.affineOpens, I.ideal U ≤ J.ideal U) : I ≤ J := H

private theorem ideal_mul_le_of_mul_le {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) :
    F.ideal W * J.ideal W ≤ F.ideal W * J'.ideal W := h W

private theorem exists_regular_local_generator {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : ideal_sheaf_condition_3 F) (x : Y) :
    ∃ (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens))), x ∈ (W : Y.Opens) ∧
      t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens)) ∧ F.ideal W = Ideal.span {t} := by
  unfold ideal_sheaf_condition_3 at hF
  exact hF x

private theorem exists_pow_mul_mem_of_localization_1 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (r : R) [IsLocalization.Away r S] (I : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) I) : ∃ n : ℕ, r ^ n * x ∈ I := by
  rw [IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers r) (S := S)] at hx
  obtain ⟨w, hy⟩ := hx
  rw [← map_mul] at hy
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := Submonoid.powers r) (S := S)).mp hy
  obtain ⟨p, hp⟩ : ∃ p : ℕ, r ^ p = (c : R) := c.2
  obtain ⟨q, hq⟩ : ∃ q : ℕ, r ^ q = (w.2 : R) := w.2.2
  refine ⟨p + q, ?_⟩
  have h2 : r ^ (p + q) * x = (c : R) * (w.1 : R) := by
    rw [pow_add, hp, hq, ← hc]; ring
  rw [h2]
  exact I.mul_mem_left _ w.1.2

private theorem ideal_le_of_regular_mul_le {Y : Scheme.{u}} {F J J' : Y.IdealSheafData}
    (h : F * J ≤ F * J') (W : Y.affineOpens) (t : Γ(Y, (W : Y.Opens)))
    (h_le_891 : F.ideal W = Ideal.span {t}) (ht : t ∈ nonZeroDivisors Γ(Y, (W : Y.Opens))) :
    J.ideal W ≤ J'.ideal W := by
  intro b hb
  have h1 : t * b ∈ F.ideal W * J.ideal W := by
    rw [h_le_891]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hb
  have h2 : t * b ∈ F.ideal W * J'.ideal W := ideal_mul_le_of_mul_le h W h1
  rw [h_le_891, Ideal.mem_span_singleton_mul] at h2
  obtain ⟨j, hj, h_le_7686⟩ := h2
  have h3 : (b - j) * t = 0 := by
    rw [sub_mul, mul_comm b t, mul_comm j t, h_le_7686, sub_self]
  have h4 : b = j := eq_of_sub_eq_zero ((mem_nonZeroDivisors_iff.mp ht).2 (b - j) h3)
  rw [h4]
  exact hj

private theorem span_top_of_basic_open_cover {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(Y, U))
    (h : ∀ x : Y, x ∈ U → ∃ f : s, x ∈ Y.basicOpen (f : Γ(Y, U))) :
    Ideal.span s = ⊤ := by
  rw [← IsAffineOpen.self_le_iSup_basicOpen_iff hU]
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr (h x hx)

theorem ideal_sheaf_condition_3.ideal_mul_le_mul_cancel_left {F J J' : Y.IdealSheafData}
    (hF : ideal_sheaf_condition_3 F) (h : F * J ≤ F * J') : J ≤ J' := by
  refine le_of_affine_ideal_le fun U => ?_
  intro b hb
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have hcover :
      Ideal.span {g : Γ(Y, (U : Y.Opens)) | ∃ n : ℕ, g ^ n * b ∈ J'.ideal U} = ⊤ := by
    refine span_top_of_basic_open_cover hU _ ?_
    intro x hx
    obtain ⟨V, t, hxV, h_loc_7232, h_loc_6618⟩ := exists_regular_local_generator hF x
    have h_mem_1941 : x ∈ (U : Y.Opens) ⊓ (V : Y.Opens) := ⟨hx, hxV⟩
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter hU V.2 x h_mem_1941
    have h_loc_7951 : Y.affineBasicOpen f = Y.affineBasicOpen g := Subtype.ext hfg
    have hcan : J.ideal (Y.affineBasicOpen f) ≤ J'.ideal (Y.affineBasicOpen f) := by
      rw [h_loc_7951]
      refine ideal_le_of_regular_mul_le h (Y.affineBasicOpen g)
        ((Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom t) ?_ ?_
      · rw [← F.map_ideal_basicOpen V g, h_loc_6618, Ideal.map_span, Set.image_singleton]
        rfl
      · have := V.2.isLocalization_basicOpen g
        exact IsLocalization.nonZeroDivisors_le_comap (.powers g) Γ(Y, Y.basicOpen g) h_loc_7232
    have h_loc_25122 : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ J.ideal (Y.affineBasicOpen f) := by
      rw [← J.map_ideal_basicOpen U f]
      exact Ideal.mem_map_of_mem _ hb
    have h_loc_3303 : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom b
        ∈ Ideal.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (J'.ideal U) := by
      have h_loc_24174 := hcan h_loc_25122
      rwa [← J'.map_ideal_basicOpen U f] at h_loc_24174
    have := hU.isLocalization_basicOpen f
    obtain ⟨n, hn⟩ :=
      exists_pow_mul_mem_of_localization_1 (S := Γ(Y, Y.basicOpen f)) f (J'.ideal U) b h_loc_3303
    exact ⟨⟨f, n, hn⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (J'.ideal U) _ hcover b ?_
  intro r
  have hr : ∃ n : ℕ, (r : Γ(Y, (U : Y.Opens))) ^ n * b ∈ J'.ideal U := r.2
  obtain ⟨n, hn⟩ := hr
  exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem ideal_sheaf_condition_3.laurent_coefficient_bound {F J J' : Y.IdealSheafData}
    (hF : ideal_sheaf_condition_3 F) (h : F * J = F * J') : J = J' :=
  le_antisymm (hF.ideal_mul_le_mul_cancel_left (le_of_eq h)) (hF.ideal_mul_le_mul_cancel_left (le_of_eq h.symm))

private theorem exists_affine_open_mem_le (Z : Scheme.{u}) (x : Z) (W : Z.Opens)
    (hx : x ∈ W) : ∃ V : Z.affineOpens, x ∈ (V : Z.Opens) ∧ (V : Z.Opens) ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

private theorem coe_image_open {X' Y' : Scheme.{u}} (f : X' ⟶ Y')
    [IsOpenImmersion f] (V : X'.Opens) :
    ((f ''ᵁ V : Y'.Opens) : Set Y') = f.base '' (V : Set X') := rfl

private theorem coe_preimage_open {X' Y' : Scheme.{u}} (f : X' ⟶ Y') (V : Y'.Opens) :
    ((f ⁻¹ᵁ V : X'.Opens) : Set X') = f.base ⁻¹' (V : Set Y') := rfl

private theorem range_open_embedding {Y' : Scheme.{u}} (U : Y'.Opens) :
    Set.range U.ι.base = (U : Set Y') := U.range_ι

private theorem image_open_inclusion_le {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (U.ι ''ᵁ V : Y'.Opens) ≤ U := by
  intro z hz
  have hz' : z ∈ U.ι.base '' (V : Set U.toScheme) := hz
  obtain ⟨w, -, rfl⟩ := hz'
  have hr : U.ι.base w ∈ Set.range U.ι.base := Set.mem_range_self w
  rw [range_open_embedding] at hr
  exact hr

private theorem image_preimage_open_inclusion_1 {Y' : Scheme.{u}} (U : Y'.Opens) (D : Y'.Opens)
    (hD : D ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ D) = D := by
  apply TopologicalSpace.Opens.ext
  rw [coe_image_open, coe_preimage_open, Set.image_preimage_eq_inter_range,
    range_open_embedding]
  exact Set.inter_eq_self_of_subset_left hD

private theorem basic_open_app_restrict {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U : Y'.Opens}
    {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U) (r : Γ(Y', U)) :
    X'.basicOpen ((f.appLE U V h).hom r) = V ⊓ f ⁻¹ᵁ (Y'.basicOpen r) := by
  have h1 : (f.appLE U V h).hom r
      = (X'.presheaf.map (homOfLE h).op).hom ((f.app U).hom r) := rfl
  rw [h1, Scheme.basicOpen_res, Scheme.preimage_basicOpen]

private noncomputable def open_sections_iso {Y' : Scheme.{u}} (U : Y'.Opens)
    (V : U.toScheme.Opens) : Γ(Y', U.ι ''ᵁ V) ≅ Γ(U.toScheme, V) := U.ι.appIso V

private theorem open_sections_iso_hom {Y' : Scheme.{u}} (U : Y'.Opens) (V : U.toScheme.Opens) :
    (open_sections_iso U V).hom
      = U.ι.appLE (U.ι ''ᵁ V) V (U.ι.preimage_image_eq V).ge :=
  Scheme.Hom.appIso_hom' U.ι V

private theorem restrict_comp_app_le {X' Y' : Scheme.{u}} (f : X' ⟶ Y') {U₁ U₂ : Y'.Opens}
    (e : U₁ ≤ U₂) {V : X'.Opens} (h : V ≤ f ⁻¹ᵁ U₁) (h' : V ≤ f ⁻¹ᵁ U₂) :
    Y'.presheaf.map (homOfLE e).op ≫ f.appLE U₁ V h = f.appLE U₂ V h' :=
  Scheme.Hom.map_appLE f h (homOfLE e).op

theorem ideal_sheaf_condition_3.ideal_condition_restrict_1 {F : Y.IdealSheafData} (hF : ideal_sheaf_condition_3 F)
    (U : Y.Opens) : ideal_sheaf_condition_3 (F.comap U.ι) := by
  intro x
  obtain ⟨W, t, h_loc_1835, ht, h_le_891⟩ := hF (U.ι.base x)
  obtain ⟨V₀, h_arg_3436, h_ne_zero_1096⟩ :=
    exists_affine_open_mem_le U.toScheme x (U.ι ⁻¹ᵁ (W : Y.Opens)) h_loc_1835
  have h_loc_10711 : IsAffineOpen (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) :=
    V₀.2.image_of_isOpenImmersion U.ι
  have h_mem_474 : U.ι.base x ∈ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := ⟨x, h_arg_3436, rfl⟩
  obtain ⟨a, b, hab, hya⟩ :=
    exists_basicOpen_le_affine_inter W.2 h_loc_10711 (U.ι.base x) ⟨h_loc_1835, h_mem_474⟩
  have h_le_1174 : Y.basicOpen a ≤ U.ι ''ᵁ (V₀ : U.toScheme.Opens) := by
    rw [hab]
    exact Y.basicOpen_le b
  have h_loc_16229 : Y.basicOpen a ≤ U := h_le_1174.trans (image_open_inclusion_le U (V₀ : U.toScheme.Opens))
  have h_loc_2549 : Y.basicOpen a ≤ (W : Y.Opens) := Y.basicOpen_le a
  have h_le_2040 : U.ι ⁻¹ᵁ (Y.basicOpen a) ≤ (V₀ : U.toScheme.Opens) := by
    intro z hz
    have h2 : z ∈ U.ι ⁻¹ᵁ (U.ι ''ᵁ (V₀ : U.toScheme.Opens)) := h_le_1174 hz
    rwa [U.ι.preimage_image_eq] at h2
  have h_loc_20549 : U.toScheme.basicOpen
      ((U.ι.appLE (W : Y.Opens) (V₀ : U.toScheme.Opens) h_ne_zero_1096).hom a)
      = U.ι ⁻¹ᵁ (Y.basicOpen a) := by
    rw [basic_open_app_restrict]
    exact inf_eq_right.mpr h_le_2040
  have h_loc_483 : IsAffineOpen (U.ι ⁻¹ᵁ (Y.basicOpen a)) := by
    rw [← h_loc_20549]
    exact V₀.2.basicOpen _
  have h_loc_2541 : U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a)) = Y.basicOpen a :=
    image_preimage_open_inclusion_1 U (Y.basicOpen a) h_loc_16229
  have h_le_1605 : (U.ι ''ᵁ (U.ι ⁻¹ᵁ (Y.basicOpen a))) ≤ (W : Y.Opens) := by
    rw [h_loc_2541]
    exact h_loc_2549
  have h_le_383 : (U.ι ⁻¹ᵁ (Y.basicOpen a)) ≤ U.ι ⁻¹ᵁ (W : Y.Opens) := fun z hz => h_loc_2549 hz
  refine ⟨⟨U.ι ⁻¹ᵁ (Y.basicOpen a), h_loc_483⟩,
    (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_le_383).hom t, hya, ?_, ?_⟩
  · have := W.2.isLocalization_basicOpen a
    have ht' : (Y.presheaf.map (homOfLE h_loc_2549).op).hom t
        ∈ nonZeroDivisors Γ(Y, Y.basicOpen a) :=
      IsLocalization.nonZeroDivisors_le_comap (.powers a) Γ(Y, Y.basicOpen a) ht
    have h_loc_13633 : Y.presheaf.map (homOfLE h_loc_2549).op ≫ Y.presheaf.map (eqToHom h_loc_2541).op ≫
        (open_sections_iso U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom
        = U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_le_383 := by
      rw [open_sections_iso_hom, ← Category.assoc, ← Functor.map_comp]
      have h3 : eqToHom h_loc_2541 ≫ homOfLE h_loc_2549 = homOfLE h_le_1605 := Subsingleton.elim _ _
      have h_loc_24669 : (homOfLE h_loc_2549).op ≫ (eqToHom h_loc_2541).op = (homOfLE h_le_1605).op := by
        rw [← op_comp, h3]
      rw [h_loc_24669]
      exact restrict_comp_app_le U.ι h_le_1605 _ h_le_383
    have hfin : (U.ι.appLE (W : Y.Opens) (U.ι ⁻¹ᵁ (Y.basicOpen a)) h_le_383).hom t
        = (open_sections_iso U (U.ι ⁻¹ᵁ (Y.basicOpen a))).hom.hom
            ((Y.presheaf.map (eqToHom h_loc_2541).op).hom
              ((Y.presheaf.map (homOfLE h_loc_2549).op).hom t)) := by
      rw [← h_loc_13633]
      rfl
    rw [hfin]
    exact iso_preserves_non_zero_divisors
      (Y.presheaf.mapIso (eqToIso h_loc_2541).op ≪≫ open_sections_iso U (U.ι ⁻¹ᵁ (Y.basicOpen a))) ht'
  · rw [Scheme.IdealSheafData.comap_ideal_affine F U.ι W
      ⟨U.ι ⁻¹ᵁ (Y.basicOpen a), h_loc_483⟩ h_le_383, h_le_891, Ideal.map_span, Set.image_singleton]

theorem ideal_sheaf_condition_3.comap_mul_le_cancel_left {F : Y.IdealSheafData}
    (hF : ideal_sheaf_condition_3 F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J ≤ F.comap U.ι * J') : J ≤ J' :=
  (hF.ideal_condition_restrict_1 U).ideal_mul_le_mul_cancel_left h

theorem ideal_sheaf_condition_3.comap_mul_left_cancel {F : Y.IdealSheafData}
    (hF : ideal_sheaf_condition_3 F) (U : Y.Opens) {J J' : U.toScheme.IdealSheafData}
    (h : F.comap U.ι * J = F.comap U.ι * J') : J = J' :=
  (hF.ideal_condition_restrict_1 U).laurent_coefficient_bound h

private theorem mem_colon_span_of_forall {R : Type*} [CommRing R] (I : Ideal R) (s : Set R)
    (x : R) (h : ∀ g ∈ s, x * g ∈ I) : x ∈ I.colon (Submodule.span R s) := by
  refine Submodule.mem_colon.2 ?_
  intro p hp
  rw [smul_eq_mul]
  induction hp using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => rw [mul_zero]; exact zero_mem I
  | add y z _ _ ihy ihz => rw [mul_add]; exact add_mem ihy ihz
  | smul c y _ ih =>
    rw [smul_eq_mul, ← mul_assoc, mul_comm x c, mul_assoc]
    exact I.mul_mem_left c ih

private theorem map_colon_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (I J : Ideal R) (blo_104 : J.FG) :
    Ideal.map (algebraMap R S) (I.colon J) =
      (Ideal.map (algebraMap R S) I).colon (Ideal.map (algebraMap R S) J) := by
  refine le_antisymm ?_ ?_
  · have hsub : Ideal.map (algebraMap R S) (I.colon J) * Ideal.map (algebraMap R S) J ≤
        Ideal.map (algebraMap R S) I := by
      rw [← Ideal.map_mul]
      refine Ideal.map_mono (Ideal.mul_le.2 ?_)
      intro a ha b hb
      have ha' := Submodule.mem_colon.mp ha b hb
      rwa [smul_eq_mul] at ha'
    intro z hz
    refine Submodule.mem_colon.2 ?_
    intro p hp
    rw [smul_eq_mul]
    exact hsub (Ideal.mul_mem_mul hz hp)
  · intro b hb
    obtain ⟨s, hs⟩ := blo_104
    obtain ⟨w, hab⟩ := IsLocalization.surj (M := Submonoid.powers r) b
    have key : ∀ g ∈ (s : Set R), ∃ n : ℕ, r ^ n * (w.1 * g) ∈ I := by
      intro g hg
      have h_loc_14347 : g ∈ J := by
        rw [← hs]; exact Submodule.subset_span hg
      have h1 := Submodule.mem_colon.mp hb (algebraMap R S g) (Ideal.mem_map_of_mem _ h_loc_14347)
      rw [smul_eq_mul] at h1
      have h2 : algebraMap R S (w.1 * g) ∈ Ideal.map (algebraMap R S) I := by
        have heq : algebraMap R S (w.1 * g) =
            b * algebraMap R S g * algebraMap R S (w.2 : R) := by
          rw [map_mul, ← hab]; ring
        rw [heq]
        exact Ideal.mul_mem_right _ _ h1
      exact exists_pow_mul_mem_of_localization_1 r I (w.1 * g) h2
    choose! n hn using key
    have h_loc_24857 : r ^ (s.sup n) * w.1 ∈ I.colon J := by
      rw [← hs]
      refine mem_colon_span_of_forall I (↑s) (r ^ (s.sup n) * w.1) ?_
      intro g hg
      have hle : n g ≤ s.sup n := Finset.le_sup (Finset.mem_coe.mp hg)
      have hg' := hn g hg
      have ten_101 : r ^ (s.sup n - n g) * r ^ (n g) = r ^ (s.sup n) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have twisted_real_part_cosine_bound : r ^ (s.sup n) * w.1 * g = r ^ (s.sup n - n g) * (r ^ (n g) * (w.1 * g)) := by
        rw [← ten_101]; ring
      rw [twisted_real_part_cosine_bound]
      exact I.mul_mem_left _ hg'
    have hmem : r ^ (s.sup n) * (w.2 : R) ∈ Submonoid.powers r :=
      mul_mem (pow_mem (Submonoid.mem_powers r) _) w.2.2
    have hunit : IsUnit (algebraMap R S (r ^ (s.sup n) * (w.2 : R))) :=
      IsLocalization.map_units (M := Submonoid.powers r) S
        ⟨r ^ (s.sup n) * (w.2 : R), hmem⟩
    obtain ⟨v, wed_100⟩ := hunit.exists_right_inv
    have hb2 : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) ∈
        Ideal.map (algebraMap R S) (I.colon J) := by
      have heq : b * algebraMap R S (r ^ (s.sup n) * (w.2 : R)) =
          algebraMap R S (r ^ (s.sup n) * w.1) := by
        rw [map_mul, map_mul, ← hab]; ring
      rw [heq]
      exact Ideal.mem_map_of_mem _ h_loc_24857
    have hbv := Ideal.mul_mem_right v (Ideal.map (algebraMap R S) (I.colon J)) hb2
    rw [mul_assoc, wed_100, mul_one] at hbv
    exact hbv

theorem colon_map_basic_open [IsLocallyNoetherian Y]
    (I' F : Y.IdealSheafData) (U : Y.affineOpens) (f : Γ(Y, U)) :
    Ideal.map (CommRingCat.Hom.hom (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op))
        ((I'.ideal U).colon (F.ideal U)) =
      (I'.ideal (Y.affineBasicOpen f)).colon (F.ideal (Y.affineBasicOpen f)) := by
  have := IsLocallyNoetherian.component_noetherian U
  have : IsLocalization.Away f Γ(Y, Y.basicOpen f) := U.2.isLocalization_basicOpen f
  have key := map_colon_flat (S := Γ(Y, Y.basicOpen f)) f (I'.ideal U) (F.ideal U)
    (IsNoetherian.noetherian (F.ideal U))
  rw [← I'.map_ideal_basicOpen U f, ← F.map_ideal_basicOpen U f]
  exact key

def ideal_sheaf_quotient [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := (I'.ideal U).colon (F.ideal U)
  map_ideal_basicOpen := colon_map_basic_open I' F

@[simp]
theorem ideal_colon [IsLocallyNoetherian Y] (I' F : Y.IdealSheafData)
    (U : Y.affineOpens) :
    (ideal_sheaf_quotient I' F).ideal U = (I'.ideal U).colon (F.ideal U) :=
  rfl

private theorem mul_colon_eq_of_principal {R : Type*} [CommRing R] {P J : Ideal R}
    (hP : ∃ f : R, P = Ideal.span {f}) (blo_104 : J ≤ P) : P * J.colon P = J := by
  obtain ⟨f, rfl⟩ := hP
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (blo_104 hy)
    have hc : c ∈ J.colon (Ideal.span {f}) := by
      refine Submodule.mem_colon.2 ?_
      intro p hp
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [smul_eq_mul]
      have twisted_real_part_cosine_bound : c * (d * f) = d * (c * f) := by ring
      rw [twisted_real_part_cosine_bound]
      exact J.mul_mem_left d hy
    have hmem := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) hc
    rwa [mul_comm f c] at hmem

private theorem principal_of_restrict_principal {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    {W W' : Y'.affineOpens} (hW : W = W')
    (h : ∃ f : Γ(Y', W'), F.ideal W' = Ideal.span {f}) :
    ∃ f : Γ(Y', W), F.ideal W = Ideal.span {f} := by
  subst hW
  exact h

private theorem exists_basic_open_principal {Y' : Scheme.{u}} (F : Y'.IdealSheafData)
    (hF : ideal_sheaf_condition_3 F) (U : Y'.affineOpens) (y : Y')
    (hy : y ∈ (U : Y'.Opens)) :
    ∃ g : Γ(Y', U), y ∈ Y'.basicOpen g ∧
      ∃ f : Γ(Y', Y'.affineBasicOpen g), F.ideal (Y'.affineBasicOpen g) = Ideal.span {f} := by
  obtain ⟨V, definable_iterate_growth_bounds, hyV, h_ne_zero_128, h_le_6571⟩ := hF y
  obtain ⟨g, h, heq, hyg⟩ := exists_basicOpen_le_affine_inter U.2 V.2 y ⟨hy, hyV⟩
  refine ⟨g, hyg, ?_⟩
  have h_loc_10004 : Y'.affineBasicOpen g = Y'.affineBasicOpen h := Subtype.ext heq
  refine principal_of_restrict_principal F h_loc_10004 ?_
  have is_unit_of_matrix_base_change := F.map_ideal_basicOpen V h
  rw [h_le_6571, Ideal.map_span, Set.image_singleton] at is_unit_of_matrix_base_change
  exact ⟨_, is_unit_of_matrix_base_change.symm⟩

private theorem span_eq_top_of_pointwise_cover {Y' : Scheme.{u}} (U : Y'.affineOpens)
    (T : Set Γ(Y', U))
    (hcov : ∀ y : Y', y ∈ (U : Y'.Opens) → ∃ g ∈ T, y ∈ Y'.basicOpen g) :
    Ideal.span T = ⊤ := by
  refine span_top_of_basic_open_cover U.2 T ?_
  intro y hy
  obtain ⟨g, h_loc_1514, hyg⟩ := hcov y hy
  exact ⟨⟨g, h_loc_1514⟩, hyg⟩

private theorem local_factorization_on_basic_open {Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (F I' : Y'.IdealSheafData) (h_le_4670 : ∀ U : Y'.affineOpens, I'.ideal U ≤ F.ideal U)
    (U : Y'.affineOpens) (x : Γ(Y', U)) (hx : x ∈ I'.ideal U) (g : Γ(Y', U))
    (f : Γ(Y', Y'.affineBasicOpen g))
    (hf : F.ideal (Y'.affineBasicOpen g) = Ideal.span {f}) :
    ∃ n : ℕ, g ^ n * x ∈ F.ideal U * (I'.ideal U).colon (F.ideal U) := by
  have : IsLocalization.Away g Γ(Y', Y'.basicOpen g) := U.2.isLocalization_basicOpen g
  have h1 : Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
      (F.ideal U * (I'.ideal U).colon (F.ideal U)) = I'.ideal (Y'.affineBasicOpen g) := by
    rw [Ideal.map_mul, F.map_ideal_basicOpen U g,
      colon_map_basic_open I' F U g]
    exact mul_colon_eq_of_principal ⟨f, hf⟩ (h_le_4670 (Y'.affineBasicOpen g))
  have h2 : (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op)) x ∈
      Ideal.map (CommRingCat.Hom.hom (Y'.presheaf.map (homOfLE (Y'.basicOpen_le g)).op))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := by
    rw [h1, ← I'.map_ideal_basicOpen U g]
    exact Ideal.mem_map_of_mem _ hx
  have h3 : algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g) x ∈
      Ideal.map (algebraMap Γ(Y', U) Γ(Y', Y'.basicOpen g))
        (F.ideal U * (I'.ideal U).colon (F.ideal U)) := h2
  exact exists_pow_mul_mem_of_localization_1 g _ x h3

theorem ideal_sheaf_condition_3.mul_ideal_quotient_eq [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : ideal_sheaf_condition_3 F) (hI : I' ≤ F) :
    F * ideal_sheaf_quotient I' F = I' := by
  have h_le_4670 : ∀ U : Y.affineOpens, I'.ideal U ≤ F.ideal U := fun U => hI U
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [mul_ideal_affine, ideal_colon]
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro a ha b hb
    have hb' := Submodule.mem_colon.mp hb a ha
    rw [smul_eq_mul] at hb'
    rw [mul_comm a b]
    exact hb'
  · intro x hx
    have hlo_136 : Ideal.span {g : Γ(Y, U) | ∃ f : Γ(Y, Y.affineBasicOpen g),
        F.ideal (Y.affineBasicOpen g) = Ideal.span {f}} = ⊤ := by
      refine span_eq_top_of_pointwise_cover U _ ?_
      intro y hy
      obtain ⟨g, hyg, hfg⟩ := exists_basic_open_principal F hF U y hy
      exact ⟨g, hfg, hyg⟩
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hlo_136 x ?_
    intro r
    have hr : ∃ f : Γ(Y, Y.affineBasicOpen (r : Γ(Y, U))),
        F.ideal (Y.affineBasicOpen (r : Γ(Y, U))) = Ideal.span {f} := r.2
    obtain ⟨f, hf⟩ := hr
    obtain ⟨n, hn⟩ := local_factorization_on_basic_open F I' h_le_4670 U x hx (r : Γ(Y, U)) f hf
    exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

theorem ideal_sheaf_condition_3.exists_adjoin_denominator [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : ideal_sheaf_condition_3 F) (hI : I' ≤ F) :
    ∃ J : Y.IdealSheafData, F * J = I' :=
  ⟨ideal_sheaf_quotient I' F, hF.mul_ideal_quotient_eq hI⟩

theorem ideal_sheaf_condition_3.exists_unique_ideal_factor [IsLocallyNoetherian Y]
    {F I' : Y.IdealSheafData} (hF : ideal_sheaf_condition_3 F) (hI : I' ≤ F) :
    ∃! J : Y.IdealSheafData, F * J = I' := by
  refine ⟨ideal_sheaf_quotient I' F, hF.mul_ideal_quotient_eq hI, ?_⟩
  intro J blo_104
  exact hF.laurent_coefficient_bound (blo_104.trans (hF.mul_ideal_quotient_eq hI).symm)

variable {X X₁ : Scheme.{u}}

theorem comap_le_pullback_pow (π : X₁ ⟶ X) {Z I : X.IdealSheafData} {n : ℕ}
    (hI : I ≤ Z ^ n) : I.comap π ≤ pullback_ideal_sheaf π Z ^ n := by
  rw [ideal_sheaf_pullback_eq_comap, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
  apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
  exact hI

theorem exists_unique_transform_factor [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (int_109 : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z))
    (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, pullback_ideal_sheaf π Z ^ n * J = I.comap π :=
  (int_109.pow n).exists_unique_ideal_factor (comap_le_pullback_pow π hI)

theorem exists_unique_ideal_transform [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : ideal_morphism_condition π Z) (hI : I ≤ Z ^ n) :
    ∃! J : X₁.IdealSheafData, pullback_ideal_sheaf π Z ^ n * J = I.comap π := by
  have int_109 : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z) := by
    rw [ideal_sheaf_pullback_eq_comap]
    exact hπ.1
  exact exists_unique_transform_factor π Z I n int_109 hI

def controlled_transform [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z I : X.IdealSheafData)
    (n : ℕ) (h_arg_7503 : ideal_morphism_condition π Z) (_hI : I ≤ Z ^ n) : X₁.IdealSheafData :=
  ideal_sheaf_quotient (I.comap π) (pullback_ideal_sheaf π Z ^ n)

theorem exceptional_pow_mul_controlled_transform [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : ideal_morphism_condition π Z) (hI : I ≤ Z ^ n) :
    pullback_ideal_sheaf π Z ^ n * controlled_transform π Z I n hπ hI = I.comap π := by
  have int_109 : ideal_sheaf_condition_3 (pullback_ideal_sheaf π Z) := by
    rw [ideal_sheaf_pullback_eq_comap]
    exact hπ.1
  have hle : I.comap π ≤ pullback_ideal_sheaf π Z ^ n := comap_le_pullback_pow π hI
  exact (int_109.pow n).mul_ideal_quotient_eq hle

theorem eq_controlled_transform [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (n : ℕ) (hπ : ideal_morphism_condition π Z) (hI : I ≤ Z ^ n)
    (J : X₁.IdealSheafData) (blo_104 : pullback_ideal_sheaf π Z ^ n * J = I.comap π) :
    J = controlled_transform π Z I n hπ hI :=
  (exists_unique_ideal_transform π Z I n hπ hI).unique blo_104
    (exceptional_pow_mul_controlled_transform π Z I n hπ hI)

theorem controlled_transform_one_spec [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : ideal_morphism_condition π Z) (hI : I ≤ Z) :
    is_ideal_transform π Z I (controlled_transform π Z I 1 hπ (by simpa using hI)) := by
  have h := exceptional_pow_mul_controlled_transform π Z I 1 hπ (by simpa using hI)
  rw [pow_one] at h
  exact h

theorem exists_unique_controlled_transform_one [IsLocallyNoetherian X₁] (π : X₁ ⟶ X)
    (Z I : X.IdealSheafData) (hπ : ideal_morphism_condition π Z) (hI : I ≤ Z) :
    ∃! J : X₁.IdealSheafData, is_ideal_transform π Z I J := by
  have hI1 : I ≤ Z ^ 1 := by
    rw [pow_one]
    exact hI
  have h := exists_unique_ideal_transform π Z I 1 hπ hI1
  rw [pow_one] at h
  exact h

end SchemeGeometry_7

end
