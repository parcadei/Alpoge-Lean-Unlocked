import Mathlib
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def ideal_preimage_open {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) : X₁.Opens :=
  (Z.comap π).support.compl

theorem ideal_preimage_open_eq_compl {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ideal_preimage_open π Z = (Z.comap π).support.compl := rfl

theorem ideal_preimage_open_carrier {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ((ideal_preimage_open π Z : X₁.Opens) : Set X₁) = ((Z.comap π).support : Set X₁)ᶜ := rfl

theorem comap_open_restriction {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    (transform_ideal_sheaf π Z D).comap (Scheme.Opens.ι (ideal_preimage_open π Z)) =
      (D.comap π).comap (Scheme.Opens.ι (ideal_preimage_open π Z)) := by
  have h_loc_16971 : QuasiCompact (Scheme.Opens.ι (ideal_preimage_open π Z)) := inferInstance
  have tangent_size_one_of_height_axioms : QuasiCompact
      (((D.comap π).comap (Scheme.Opens.ι (ideal_preimage_open π Z))).subschemeι) := inferInstance
  have rat_norm_inv_two_le_one : QuasiCompact
      ((((D.comap π).comap (Scheme.Opens.ι (ideal_preimage_open π Z))).subschemeι) ≫
        Scheme.Opens.ι (ideal_preimage_open π Z)) := inferInstance
  have h1 : transform_ideal_sheaf π Z D =
      ((((D.comap π).comap (Scheme.Opens.ι (ideal_preimage_open π Z))).subschemeι) ≫
        Scheme.Opens.ι (ideal_preimage_open π Z)).ker :=
    ker_restrict_subscheme (D.comap π) (ideal_preimage_open π Z)
  rw [h1]
  exact comap_kernel_open_immersion
    ((D.comap π).comap (Scheme.Opens.ι (ideal_preimage_open π Z)))
    (Scheme.Opens.ι (ideal_preimage_open π Z))

theorem comap_transform_off_center_1 {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : Set.range ⇑g.base ⊆ ((ideal_preimage_open π Z : X₁.Opens) : Set X₁)) :
    (transform_ideal_sheaf π Z D).comap g = (D.comap π).comap g := by
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (ideal_preimage_open π Z)).base := by
    rw [Scheme.Opens.range_ι]
    exact hg
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (ideal_preimage_open π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    comap_open_restriction]

theorem restrict_transform_off_center {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens) (hU : U ≤ ideal_preimage_open π Z) :
    (transform_ideal_sheaf π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine comap_transform_off_center_1 π Z D (Scheme.Opens.ι U) ?_
  rw [Scheme.Opens.range_ι]
  exact hU

theorem transform_restrict_away_from_center {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens)
    (hU : Disjoint (U : Set X₁) (((Z.comap π).support : Set X₁))) :
    (transform_ideal_sheaf π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine restrict_transform_off_center π Z D U ?_
  intro x hx
  have hx' : x ∉ ((Z.comap π).support : Set X₁) := Set.disjoint_left.mp hU hx
  exact hx'

theorem comap_transform_off_center {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : (Z.comap π).comap g = ⊤) :
    (transform_ideal_sheaf π Z D).comap g = (D.comap π).comap g := by
  have hsupp : ((((Z.comap π).comap g).support : Closeds B) : Set B)
      = ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hempty : ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) = ∅ := by
    rw [← hsupp, hg]
    simp
  have hbase : ∀ b : B, ⇑g.base b ∈ ((ideal_preimage_open π Z : X₁.Opens) : Set X₁) := by
    intro b
    rw [ideal_preimage_open_carrier]
    simp only [Set.mem_compl_iff]
    intro hmem
    have hb : b ∈ ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := hmem
    rw [hempty] at hb
    simp at hb
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (ideal_preimage_open π Z)).base := by
    rintro x ⟨b, rfl⟩
    have h0 : ⇑g.base b ∈ ((ideal_preimage_open π Z : X₁.Opens) : Set X₁) := hbase b
    simpa [Scheme.Opens.range_ι] using h0
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (ideal_preimage_open π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    comap_open_restriction]

end SchemeGeometry_7
