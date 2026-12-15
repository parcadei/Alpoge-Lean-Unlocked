import Mathlib
import R.ReesConstantLocalization_M20593
import R.AffineBlowupCondition_M21950
import R.LiftUnique_M92452
import R.AppLeTopEqAppTop_M41228
import R.ExistsCommonNumberField_M94334
import R.ExistsAlgebraicallyClosedLift_M27521
import R.MemSupportComapOfMemSupport_M17658
import R.ReesConstantLocalization_M59084
import R.ResolutionStepOfSmooth_M49351
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem ideal_mul_le_right_1 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [Scheme.IdealSheafData.le_def]
  intro V
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_inf.trans inf_le_right

private theorem cancel_open_inclusion {X : Scheme.{u}} (U : X.Opens) {W : Scheme.{u}}
    {a b : W ⟶ U.toScheme} (h : a ≫ U.ι = b ≫ U.ι) : a = b := by
  have : Mono U.ι := inferInstance
  exact (cancel_mono U.ι).mp h

private theorem hom_ext_of_open_cover_1 {X Y : Scheme.{u}} {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : ↥X, ∃ i, x ∈ W i) (a b : X ⟶ Y)
    (h : ∀ i, (W i).ι ≫ a = (W i).ι ≫ b) : a = b := by
  refine (Scheme.Cover.mkOfCovers ι (fun i => (W i).toScheme) (fun i => (W i).ι) ?_ ?_).hom_ext
    a b ?_
  · intro x
    obtain ⟨i, hi⟩ := hW x
    have hx : x ∈ Set.range ⇑(W i).ι := by
      rw [Scheme.Opens.range_ι]
      exact hi
    obtain ⟨y, hy⟩ := hx
    exact ⟨i, y, hy⟩
  · intro i
    infer_instance
  · intro i
    exact h i

private theorem exists_spec_iso_of_affine_open {P : Scheme.{u}} {U : P.Opens}
    (hU : IsAffineOpen U) :
    ∃ (R : Type u) (_ : CommRing R), Nonempty (U.toScheme ≅ Spec (CommRingCat.of R)) :=
  ⟨↥Γ(P, U), inferInstance, ⟨hU.isoSpec⟩⟩

theorem comap_mul_of_open_immersion {X U : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (I J : X.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  have hV : IsAffineOpen (f ''ᵁ (V : U.Opens)) := V.2.image_of_isOpenImmersion f
  have he : (V : U.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : U.Opens)) := by
    simp [Scheme.Hom.preimage_image_eq]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Scheme.IdealSheafData.comap_ideal_affine I f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.comap_ideal_affine J f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.comap_ideal_affine (I * J) f ⟨_, hV⟩ V he]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Ideal.map_mul]

theorem exists_ideal_of_spec_ideal_sheaf (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ J : Ideal R, ideal_sheaf_of_ideal J = I := by
  refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩), ?_⟩
  have h := (Scheme.IdealSheafData.equivOfIsAffine
      (X := Spec (CommRingCat.of R))).symm_apply_apply I
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h
  rw [spec_ideal_global_sections, Ideal.map_map, ← CommRingCat.hom_comp,
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  exact h

theorem subscheme_comap_equalizes {X Y P : Scheme.{u}} (f : X ⟶ Y) (u v : Y ⟶ P)
    (𝔟 : Y.IdealSheafData) (h_loc_19329 : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v) :
    (𝔟.comap f).subschemeι ≫ f ≫ u = (𝔟.comap f).subschemeι ≫ f ≫ v := by
  obtain ⟨t, ht⟩ : ∃ t : (𝔟.comap f).subscheme ⟶ 𝔟.subscheme,
      (𝔟.comap f).subschemeι ≫ f = t ≫ 𝔟.subschemeι :=
    ⟨(𝔟.comapIso f).hom ≫ Limits.pullback.snd f 𝔟.subschemeι, by
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
        Scheme.IdealSheafData.comapIso_hom_fst]⟩
  calc (𝔟.comap f).subschemeι ≫ f ≫ u
      = t ≫ 𝔟.subschemeι ≫ u := by rw [← Category.assoc, ht, Category.assoc]
    _ = t ≫ 𝔟.subschemeι ≫ v := by rw [h_loc_19329]
    _ = (𝔟.comap f).subschemeι ≫ f ≫ v := by rw [← Category.assoc, ← ht, Category.assoc]

theorem subscheme_agreement_of_comap_factorization {V V₁ P : Scheme.{u}} (f : V₁ ⟶ V) (u v : V ⟶ P)
    (𝔟 : V.IdealSheafData) (h_loc_19329 : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v)
    (e h_arg_2636 : V₁.IdealSheafData) (hmul : e * h_arg_2636 = 𝔟.comap f) :
    h_arg_2636.subschemeι ≫ f ≫ u = h_arg_2636.subschemeι ≫ f ≫ v := by
  have hle : 𝔟.comap f ≤ h_arg_2636 := by
    rw [← hmul]
    exact ideal_mul_le_right_1 e h_arg_2636
  obtain ⟨t, ht⟩ : ∃ t : h_arg_2636.subscheme ⟶ (𝔟.comap f).subscheme,
      t ≫ (𝔟.comap f).subschemeι = h_arg_2636.subschemeι :=
    ⟨Scheme.IdealSheafData.inclusion hle, Scheme.IdealSheafData.inclusion_subschemeι hle⟩
  have h3 := subscheme_comap_equalizes f u v 𝔟 h_loc_19329
  calc h_arg_2636.subschemeι ≫ f ≫ u
      = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ u := by rw [ht]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ u) := by rw [Category.assoc]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ v) := by rw [h3]
    _ = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ v := by rw [Category.assoc]
    _ = h_arg_2636.subschemeι ≫ f ≫ v := by rw [ht]

theorem affine_lift_agreement_mod_ideal {R : Type u} [CommRing R] {B W : Scheme.{u}}
    (p : B ⟶ Spec (CommRingCat.of R)) (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hp : ideal_morphism_condition p J) (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 h_arg_2636 : W.IdealSheafData)
    (h_loc_19329 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (positive_matrix_family_data : J.comap ρ = J.comap ρ')
    (h_loc_21380 : ideal_sheaf_condition_3 (J.comap ρ))
    (hfac : J.comap ρ * h_arg_2636 = 𝔞)
    (h h' : W ⟶ B) (hh : h ≫ p = ρ) (hh' : h' ≫ p = ρ') :
    h_arg_2636.subschemeι ≫ h = h_arg_2636.subschemeι ≫ h' := by
  obtain ⟨I, rfl⟩ := exists_ideal_of_spec_ideal_sheaf R J
  have hq : ideal_morphism_condition (SchemeBlowup.ideal_scheme_morphism I) (ideal_sheaf_of_ideal I) := affine_blowup_condition I
  obtain ⟨β, hβ⟩ := hq.exists_common_number_field p hp.1
  obtain ⟨α, hα⟩ := hp.exists_common_number_field (SchemeBlowup.ideal_scheme_morphism I) hq.1
  have hβα : β ≫ α = 𝟙 B := by
    refine hp.scheme_lift_unique hp.1 ?_ ?_
    · rw [Category.assoc, hα, hβ]
    · rw [Category.id_comp]
  have key := affine_agreement_of_comap_eq I ρ ρ' 𝔞 h_arg_2636 (h ≫ β) (h' ≫ β) h_loc_19329 positive_matrix_family_data h_loc_21380 hfac
    (by rw [Category.assoc, hβ, hh]) (by rw [Category.assoc, hβ, hh'])
  have hfin := congrArg (fun m => m ≫ α) key
  simp only [Category.assoc, hβα, Category.comp_id] at hfin
  exact hfin

theorem lift_agreement_of_equal_center_pullbacks {P P₁ V V₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z : P.IdealSheafData) (hπ : ideal_morphism_condition π Z) (ψ ψ' : V ⟶ P)
    (int_109 : Z.comap ψ = Z.comap ψ') (ρ : V₁ ⟶ V)
    (h_loc_21380 : ideal_sheaf_condition_3 ((Z.comap ψ).comap ρ))
    (ψ₁ h_arg_3882 : V₁ ⟶ P₁) (hψ₁ : ψ₁ ≫ π = ρ ≫ ψ) (h_arg_9394 : h_arg_3882 ≫ π = ρ ≫ ψ')
    (𝔟 : V.IdealSheafData) (h_loc_19329 : 𝔟.subschemeι ≫ ψ = 𝔟.subschemeι ≫ ψ')
    (h_arg_2636 : V₁.IdealSheafData) (hfac : (Z.comap ψ).comap ρ * h_arg_2636 = 𝔟.comap ρ)
    (U : P.Opens) (hU : IsAffineOpen U) (O : V₁.Opens)
    (hO : O ≤ (Opens.map (ρ ≫ ψ).base).obj U)
    (h_loc_12522 : O ≤ (Opens.map (ρ ≫ ψ').base).obj U) :
    (h_arg_2636.comap O.ι).subschemeι ≫ O.ι ≫ ψ₁ = (h_arg_2636.comap O.ι).subschemeι ≫ O.ι ≫ h_arg_3882 := by
  obtain ⟨R, hR, ⟨e⟩⟩ := exists_spec_iso_of_affine_open hU
  let _ : CommRing R := hR
  have hres : (ρ ≫ ψ).resLE U O hO ≫ U.ι = O.ι ≫ (ρ ≫ ψ) := by
    rw [Scheme.Hom.resLE_comp_ι]
  have h_loc_5683 : (ρ ≫ ψ').resLE U O h_loc_12522 ≫ U.ι = O.ι ≫ (ρ ≫ ψ') := by
    rw [Scheme.Hom.resLE_comp_ι]
  have h_loc_2130 : ideal_morphism_condition (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) :=
    (hπ.ideal_morphism_condition_open_pullback U.ι).ideal_morphism_comp_iso e
  have h_loc_14243 : ∀ (χ : V ⟶ P) (hχ : O ≤ (Opens.map (ρ ≫ χ).base).obj U),
      ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ χ).resLE U O hχ ≫ e.hom)
        = ((Z.comap χ).comap ρ).comap O.ι := by
    intro χ hχ
    simp only [← Scheme.IdealSheafData.comap_comp]
    congr 1
    simp [Scheme.Hom.resLE_comp_ι]
  have h_loc_19399 : ideal_sheaf_condition_3 (((Z.comap U.ι).comap e.inv).comap
      ((ρ ≫ ψ).resLE U O hO ≫ e.hom)) := by
    rw [h_loc_14243 ψ hO]
    exact h_loc_21380.marked_transform_pullback O.ι
  have h_loc_11185 : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ').resLE U O h_loc_12522 ≫ e.hom) := by
    rw [h_loc_14243 ψ hO, h_loc_14243 ψ' h_loc_12522, int_109]
  have h_loc_342 : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      * h_arg_2636.comap O.ι = (𝔟.comap ρ).comap O.ι := by
    rw [h_loc_14243 ψ hO, ← comap_mul_of_open_immersion O.ι, hfac]
  have h_loc_12914 : ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ').resLE U O h_loc_12522 ≫ e.hom) := by
    have rational_function_derivation_identity := subscheme_comap_equalizes ρ ψ ψ' 𝔟 h_loc_19329
    have rat_func_derivation_identity := subscheme_comap_equalizes O.ι (ρ ≫ ψ) (ρ ≫ ψ') (𝔟.comap ρ) rational_function_derivation_identity
    have step3 : (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ).resLE U O hO) ≫ U.ι
        = (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ').resLE U O h_loc_12522) ≫ U.ι := by
      rw [Category.assoc, Category.assoc, hres, h_loc_5683]
      exact rat_func_derivation_identity
    have step4 := cancel_open_inclusion U step3
    rw [← Category.assoc, ← Category.assoc, step4]
  have h_exists_120 : (O.ι ≫ ψ₁) ≫ π = (ρ ≫ ψ).resLE U O hO ≫ U.ι := by
    rw [hres, Category.assoc, hψ₁]
  have h_loc_6558 : (O.ι ≫ h_arg_3882) ≫ π = (ρ ≫ ψ').resLE U O h_loc_12522 ≫ U.ι := by
    rw [h_loc_5683, Category.assoc, h_arg_9394]
  have hh : Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) h_exists_120
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ).resLE U O hO ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have hh' : Limits.pullback.lift (O.ι ≫ h_arg_3882) ((ρ ≫ ψ').resLE U O h_loc_12522) h_loc_6558
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ').resLE U O h_loc_12522 ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have key := affine_lift_agreement_mod_ideal (R := R)
    (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) h_loc_2130
    ((ρ ≫ ψ).resLE U O hO ≫ e.hom) ((ρ ≫ ψ').resLE U O h_loc_12522 ≫ e.hom)
    ((𝔟.comap ρ).comap O.ι) (h_arg_2636.comap O.ι) h_loc_12914 h_loc_11185 h_loc_19399 h_loc_342
    (Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) h_exists_120)
    (Limits.pullback.lift (O.ι ≫ h_arg_3882) ((ρ ≫ ψ').resLE U O h_loc_12522) h_loc_6558) hh hh'
  have hfin := congrArg (fun m => m ≫ Limits.pullback.fst π U.ι) key
  simpa only [Category.assoc, Limits.pullback.lift_fst] using hfin

private theorem exists_factor_through_restricted_subscheme {T : Scheme.{u}} (c : T.IdealSheafData)
    (O : T.Opens) :
    ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ (c.comap O.ι).subscheme,
      k ≫ (c.comap O.ι).subschemeι ≫ O.ι = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := by
  obtain ⟨s, hs⟩ : ∃ s : Limits.pullback O.ι c.subschemeι ⟶ (c.comap O.ι).subscheme,
      s ≫ (c.comap O.ι).subschemeι = Limits.pullback.fst O.ι c.subschemeι :=
    ⟨(c.comapIso O.ι).inv, Scheme.IdealSheafData.comapIso_inv_subschemeι c O.ι⟩
  have hres : c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := Scheme.Hom.resLE_comp_ι _ _
  obtain ⟨k, hk⟩ : ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ Limits.pullback O.ι c.subschemeι,
      k ≫ Limits.pullback.fst O.ι c.subschemeι
        = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl :=
    ⟨Limits.pullback.lift _ _ hres, Limits.pullback.lift_fst _ _ _⟩
  refine ⟨k ≫ s, ?_⟩
  calc (k ≫ s) ≫ (c.comap O.ι).subschemeι ≫ O.ι
      = k ≫ (s ≫ (c.comap O.ι).subschemeι) ≫ O.ι := by simp only [Category.assoc]
    _ = k ≫ Limits.pullback.fst O.ι c.subschemeι ≫ O.ι := by rw [hs]
    _ = (k ≫ Limits.pullback.fst O.ι c.subschemeι) ≫ O.ι := by rw [Category.assoc]
    _ = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := hres

private theorem subscheme_agreement_on_open {T Y : Scheme.{u}} (c : T.IdealSheafData) (O : T.Opens)
    (f' g' : T ⟶ Y)
    (abv_100 : (c.comap O.ι).subschemeι ≫ O.ι ≫ f' = (c.comap O.ι).subschemeι ≫ O.ι ≫ g') :
    (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
  obtain ⟨k, hk⟩ := exists_factor_through_restricted_subscheme c O
  calc (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ f' := by rw [Category.assoc]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ f' := by rw [hk]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ f') := by
        rw [Category.assoc, Category.assoc]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ g') := by rw [abv_100]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ g' := by
        rw [Category.assoc, Category.assoc]
    _ = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ g' := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by rw [Category.assoc]

theorem ideal_sheaf_comparison_principle : ideal_resolution_condition.{u} := by
  intro X Y S T π Z hπ f g hfg ρ hρ f' g' hf' hg' a h_loc_19329 c hc
  have h_mem_1470 : c.subschemeι ≫ ρ ≫ f = c.subschemeι ≫ ρ ≫ g :=
    subscheme_agreement_of_comap_factorization ρ f g a h_loc_19329 ((Z.comap f).comap ρ) c hc
  have main : ∀ x : ↥(c.subscheme), ∃ O : T.Opens, c.subschemeι.base x ∈ O ∧
      (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
        = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
    intro x
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (ρ ≫ f).base (c.subschemeι.base x)
        = (ρ ≫ g).base (c.subschemeι.base x) := by
      have h := congrArg (fun m : c.subscheme ⟶ X => m.base x) h_mem_1470
      simpa using h
    obtain ⟨U, hxU, hU⟩ := X.exists_affine_open_neighborhood_1 ((ρ ≫ f).base (c.subschemeι.base x))
    refine ⟨(Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U, ⟨hxU, ?_⟩, ?_⟩
    · show (ρ ≫ g).base (c.subschemeι.base x) ∈ U
      rw [← exists_ad_nilpotent_eigenvector_of_row_pairings]
      exact hxU
    · refine subscheme_agreement_on_open c _ f' g' ?_
      exact lift_agreement_of_equal_center_pullbacks π Z hπ f g hfg ρ hρ.1 f' g' hf' hg' a h_loc_19329
        c hc U hU ((Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U)
        inf_le_left inf_le_right
  choose analytic_index_space h_loc_6777 h_loc_14139 using main
  refine hom_ext_of_open_cover_1 (fun x : ↥(c.subscheme) => c.subschemeι ⁻¹ᵁ (analytic_index_space x)) ?_ _ _ h_loc_14139
  intro y
  exact ⟨y, h_loc_6777 y⟩

end SchemeGeometry_7

end
