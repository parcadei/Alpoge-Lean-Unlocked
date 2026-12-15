import Mathlib
import R.LiftUnique_M92452
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.MemSupportComapOfMemSupport_M17658
import R.MarkedIdealReductionOfTwoLe_M44920
import R.EventuallySiegelFamilyEstimate_M47355
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem is_iso_res_le_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance

def restrict_iso_open {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    Scheme.Opens.toScheme ((Opens.map e.hom.base).obj U) ≅ Scheme.Opens.toScheme U :=
  letI := is_iso_res_le_of_iso e U
  asIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl)

@[simp]
theorem restrict_iso_open_hom {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (restrict_iso_open e U).hom = e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl :=
  rfl

def ideal_resolution_property_2 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
      (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (h_arg_882 : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (_hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ideal_sheaf_over_field_condition ((U z hz).ι ≫ p) (H z hz))
      (h_arg_2967 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (h_arg_3555 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
      (h_arg_494 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
        IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
          ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
      (h_arg_11484 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some ControlledLocalParameters → is_admissible_center ControlledLocalParameters)
      (h_arg_10097 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some ControlledLocalParameters →
          ∀ x : ↥(H z hz).subscheme,
            ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
              ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
                ControlledLocalParameters.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
      (h_arg_3888 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some ControlledLocalParameters →
          MarkedIdealTransform (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) ControlledLocalParameters μ
            (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
            ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
      (h_arg_9214 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some ControlledLocalParameters →
          ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
            MarkedIdealTransform X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (ControlledLocalParameters.comap f.hom) μ
              (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
              (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
      (W' : Scheme.{u}) (e : W' ≅ W),
    MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom)

private theorem support_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y) (Z : Y.IdealSheafData) :
    ((Z.comap e.hom).support : Set ↥X) = ⇑e.hom.base ⁻¹' (Z.support : Set ↥Y) := by
  ext x
  simp

private theorem preimage_comp_base_1 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (S : Set ↥C) :
    ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) = ⇑(f ≫ g).base ⁻¹' S := by
  ext x
  simp

private theorem iso_preimage_open_comp_inclusion {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (restrict_iso_open e U).hom ≫ U.ι = Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ e.hom := by
  rw [restrict_iso_open_hom, Scheme.Hom.resLE_comp_ι]

private theorem restrict_iso_comp_structure {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (U : Y.Opens) :
    (restrict_iso_open e U).hom ≫ (U.ι ≫ q) =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [← Category.assoc, iso_preimage_open_comp_inclusion, Category.assoc]

private theorem comap_restrict_iso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (I : Y.IdealSheafData) :
    (I.comap U.ι).comap (restrict_iso_open e U).hom =
      (I.comap e.hom).comap (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, iso_preimage_open_comp_inclusion]

private theorem restrict_iso_preimage {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (Mem : Set ↥Y) :
    ⇑(restrict_iso_open e U).hom.base ⁻¹' (⇑U.ι.base ⁻¹' Mem) =
      ⇑(Scheme.Opens.ι ((Opens.map e.hom.base).obj U)).base ⁻¹' (⇑e.hom.base ⁻¹' Mem) := by
  rw [preimage_comp_base_1, preimage_comp_base_1, iso_preimage_open_comp_inclusion]

private theorem marked_ideal_data_congr {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {I I' : W.IdealSheafData} {m : ℕ}
    {Mem h_arg_2179 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hI : I = I')
    (h_mem_862 : Mem = h_arg_2179) (int_109 : Z = Z') (h : MarkedIdealTransform W p I m Mem Z) :
    MarkedIdealTransform W p' I' m h_arg_2179 Z' := by
  subst hp
  subst hI
  subst h_mem_862
  subst int_109
  exact h

private theorem marked_ideal_reduction_congr {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ}
    {Mem h_arg_2179 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N')
    (h_mem_862 : Mem = h_arg_2179) (int_109 : Z = Z') (h : MarkedIdealReduction W p N μ Mem Z) :
    MarkedIdealReduction W p' N' μ h_arg_2179 Z' := by
  subst hp
  subst hN
  subst h_mem_862
  subst int_109
  exact h

private theorem marked_transform_iso_of_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    MarkedIdealTransform W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine MarkedIdealTransform.h_arg_5733 ?_
  rw [support_comap_iso e Z]
  exact Set.preimage_mono h

private theorem marked_transform_iso_of_two_le {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) (W' : Scheme.{u}) (e : W' ≅ W) :
    MarkedIdealTransform W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  MarkedIdealTransform.fil_101 hm

private theorem marked_transform_iso_of_factorization {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (h_loc_24055 : m ≤ μ)
    (int_109 : (Z.support : Set ↥W) ⊆ order_at_least_locus N μ) (h_arg_6460 : MarkedIdealReduction W p N μ Mem Z)
    (ih : ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    MarkedIdealTransform W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine MarkedIdealTransform.h_arg_4084 (M.comap e.hom) (N.comap e.hom) μ ?_ ?_ h_loc_24055 ?_ (ih W' e)
  · rw [hI, Scheme.IdealSheafData.ideal_sheaf_comap_mul]
  · rw [support_comap_iso e M]
    exact Set.preimage_mono hM
  · rw [support_comap_iso e Z, order_locus_comap_iso e N μ]
    exact Set.preimage_mono int_109

private theorem marked_transform_iso_of_local {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (h_arg_6460 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      MarkedIdealTransform (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      MarkedIdealTransform X (f.hom ≫ ((U z hz).ι ≫ p)) ((I.comap (U z hz).ι).comap f.hom) m
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    MarkedIdealTransform W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine MarkedIdealTransform.localize
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.mem_support_comap_of_mem_support] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.mem_support_comap_of_mem_support] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.mem_support_comap_of_mem_support] at hz'
    exact marked_ideal_data_congr (restrict_iso_comp_structure p e (U (e.hom.base z') hz))
      (comap_restrict_iso e (U (e.hom.base z') hz) I)
      (restrict_iso_preimage e (U (e.hom.base z') hz) Mem)
      (comap_restrict_iso e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (restrict_iso_open e (U (e.hom.base z') hz)))

private theorem marked_reduction_iso_of_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine MarkedIdealReduction.h_arg_5733 ?_
  rw [support_comap_iso e Z]
  exact Set.preimage_mono h

private theorem marked_reduction_iso_of_two_le {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h_loc_24055 : 2 ≤ μ) (W' : Scheme.{u}) (e : W' ≅ W) :
    MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  MarkedIdealReduction.fil_101 h_loc_24055

private theorem marked_reduction_iso_of_local {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (h_arg_6460 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      MarkedIdealReduction (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      MarkedIdealReduction X (f.hom ≫ ((U z hz).ι ≫ p)) ((N.comap (U z hz).ι).comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine MarkedIdealReduction.x_loc_6
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.mem_support_comap_of_mem_support] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.mem_support_comap_of_mem_support] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.mem_support_comap_of_mem_support] at hz'
    exact marked_ideal_reduction_congr (restrict_iso_comp_structure p e (U (e.hom.base z') hz))
      (comap_restrict_iso e (U (e.hom.base z') hz) N)
      (restrict_iso_preimage e (U (e.hom.base z') hz) Mem)
      (comap_restrict_iso e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (restrict_iso_open e (U (e.hom.base z') hz)))

private theorem marked_transform_of_local_cover (hT : ideal_resolution_property_2.{u}) {k : Type u} [Field k]
    (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData)
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), ideal_sheaf_over_field_condition ((U z hz).ι ≫ p) (H z hz))
    (h_loc_1383 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (h_arg_3038 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (h_arg_14573 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
    (h_arg_14132 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some ControlledLocalParameters → is_admissible_center ControlledLocalParameters)
    (h_mem_581 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some ControlledLocalParameters →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
            ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
              ControlledLocalParameters.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
    (h_arg_5887 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some ControlledLocalParameters →
        MarkedIdealTransform (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) ControlledLocalParameters μ
          (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some ControlledLocalParameters →
        ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
          MarkedIdealTransform X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (ControlledLocalParameters.comap f.hom) μ
            (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
            (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  hT k W p N μ Mem Z U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 h_arg_5887 ih W' e

private theorem marked_ideal_transform_of_iso (hT : ideal_resolution_property_2.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : MarkedIdealTransform W p I m Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      MarkedIdealTransform W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @MarkedIdealTransform.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      MarkedIdealTransform W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => marked_transform_iso_of_support_subset W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => marked_transform_iso_of_two_le W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM h_loc_24055 int_109 h_loc_16015 h_loc_15080 =>
      marked_transform_iso_of_factorization W p I m Mem Z M N μ hI hM h_loc_24055 int_109 h_loc_16015 h_loc_15080)
    (fun {W p I m Mem Z} U hU h_loc_16015 h_loc_15080 =>
      marked_transform_iso_of_local W p I m Mem Z U hU h_loc_16015 h_loc_15080)
    (fun {W p N μ Mem Z} h => marked_reduction_iso_of_support_subset W p N μ Mem Z h)
    (fun {W p N μ Mem Z} h_loc_24055 => marked_reduction_iso_of_two_le W p N μ Mem Z h_loc_24055)
    (fun {W p N μ Mem Z} U hU h_loc_16015 h_loc_15080 =>
      marked_reduction_iso_of_local W p N μ Mem Z U hU h_loc_16015 h_loc_15080)
    (fun {W p N μ Mem Z} U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 h_arg_5887 h_loc_15080 =>
      marked_transform_of_local_cover hT W p N μ Mem Z U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581
        h_arg_5887 h_loc_15080)
    W p I m Mem Z h

private theorem marked_ideal_reduction_of_iso (hT : ideal_resolution_property_2.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : MarkedIdealReduction W p N μ Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @MarkedIdealReduction.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      MarkedIdealTransform W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => marked_transform_iso_of_support_subset W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => marked_transform_iso_of_two_le W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM h_loc_24055 int_109 h_loc_16015 h_loc_15080 =>
      marked_transform_iso_of_factorization W p I m Mem Z M N μ hI hM h_loc_24055 int_109 h_loc_16015 h_loc_15080)
    (fun {W p I m Mem Z} U hU h_loc_16015 h_loc_15080 =>
      marked_transform_iso_of_local W p I m Mem Z U hU h_loc_16015 h_loc_15080)
    (fun {W p N μ Mem Z} h => marked_reduction_iso_of_support_subset W p N μ Mem Z h)
    (fun {W p N μ Mem Z} h_loc_24055 => marked_reduction_iso_of_two_le W p N μ Mem Z h_loc_24055)
    (fun {W p N μ Mem Z} U hU h_loc_16015 h_loc_15080 =>
      marked_reduction_iso_of_local W p N μ Mem Z U hU h_loc_16015 h_loc_15080)
    (fun {W p N μ Mem Z} U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581 h_arg_5887 h_loc_15080 =>
      marked_transform_of_local_cover hT W p N μ Mem Z U hU H hH h_loc_1383 h_arg_3038 J h_arg_14573 h_arg_14132 h_mem_581
        h_arg_5887 h_loc_15080)
    W p N μ Mem Z h

theorem MarkedIdealTransform.marked_ideal_transform_iso (hT : ideal_resolution_property_2.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : MarkedIdealTransform W p I m Mem Z) :
    MarkedIdealTransform W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  marked_ideal_transform_of_iso hT W p I m Mem Z h W' e

theorem MarkedIdealReduction.marked_ideal_transform_iso (hT : ideal_resolution_property_2.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : MarkedIdealReduction W p N μ Mem Z) :
    MarkedIdealReduction W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  marked_ideal_reduction_of_iso hT W p N μ Mem Z h W' e

theorem MarkedIdealTransform.closed_locus_iso_transport (hT : ideal_resolution_property_2.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : MarkedIdealTransform W p I m Mem Z) :
    MarkedIdealTransform W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact MarkedIdealTransform.marked_ideal_transform_iso hT e h

theorem MarkedIdealReduction.closed_locus_iso_transport (hT : ideal_resolution_property_2.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : MarkedIdealReduction W p N μ Mem Z) :
    MarkedIdealReduction W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact MarkedIdealReduction.marked_ideal_transform_iso hT e h

end SchemeGeometry_7

end
