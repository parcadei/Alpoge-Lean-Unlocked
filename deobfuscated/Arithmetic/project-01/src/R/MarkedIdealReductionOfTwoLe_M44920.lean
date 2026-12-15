import Mathlib
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

mutual

inductive MarkedIdealTransform {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | h_arg_5733 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      MarkedIdealTransform W p I m Mem Z
  | fil_101 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hm : 2 ≤ m) :
      MarkedIdealTransform W p I m Mem Z
  | h_arg_4084 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (M N : W.IdealSheafData) (μ : ℕ)
      (hI : I = M * N)
      (hM : (M.support : Set ↥W) ⊆ Mem)
      (h_loc_24055 : m ≤ μ)
      (int_109 : (Z.support : Set ↥W) ⊆ order_at_least_locus N μ)
      (h_loc_16015 : MarkedIdealReduction W p N μ Mem Z) :
      MarkedIdealTransform W p I m Mem Z
  | localize {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (h_loc_16015 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        MarkedIdealTransform (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      MarkedIdealTransform W p I m Mem Z

inductive MarkedIdealReduction {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | h_arg_5733 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      MarkedIdealReduction W p N μ Mem Z
  | fil_101 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h_loc_24055 : 2 ≤ μ) :
      MarkedIdealReduction W p N μ Mem Z
  | x_loc_6 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (h_loc_16015 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        MarkedIdealReduction (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      MarkedIdealReduction W p N μ Mem Z
  | ten_variable_degree_induction {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ideal_sheaf_over_field_condition ((U z hz).ι ≫ p) (H z hz))
      (h_loc_1383 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (h_arg_3038 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option ((H z hz).subscheme.IdealSheafData))
      (h_arg_14573 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
        IsOpen ((H z hz).subschemeι.base ⁻¹'
          (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
      (h_arg_14132 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
        J z hz = some ControlledLocalParameters → is_admissible_center ControlledLocalParameters)
      (h_mem_581 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
        J z hz = some ControlledLocalParameters →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
          ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
            ControlledLocalParameters.comap V.ι =
              (((N.comap (U z hz).ι).comap (H z hz).subschemeι)).comap V.ι)
      (h_arg_5887 : ∀ (z : ↥W) (hz : z ∈ Z.support) (ControlledLocalParameters : (H z hz).subscheme.IdealSheafData),
        J z hz = some ControlledLocalParameters →
        MarkedIdealTransform (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) ControlledLocalParameters μ
          (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
      MarkedIdealReduction W p N μ Mem Z

end

theorem MarkedIdealTransform.marked_transform_of_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    MarkedIdealTransform W p I m Mem Z :=
  MarkedIdealTransform.h_arg_5733 h

theorem MarkedIdealTransform.marked_ideal_reduction_of_two_le {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) :
    MarkedIdealTransform W p I m Mem Z :=
  MarkedIdealTransform.fil_101 hm

theorem MarkedIdealReduction.marked_transform_of_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    MarkedIdealReduction W p N μ Mem Z :=
  MarkedIdealReduction.h_arg_5733 h

theorem MarkedIdealReduction.marked_ideal_reduction_of_two_le {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h_loc_24055 : 2 ≤ μ) :
    MarkedIdealReduction W p N μ Mem Z :=
  MarkedIdealReduction.fil_101 h_loc_24055

end SchemeGeometry_7
