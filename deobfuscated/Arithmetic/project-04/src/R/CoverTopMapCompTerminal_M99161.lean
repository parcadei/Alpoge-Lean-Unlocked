import Mathlib
import R.BlowupSequenceOpenCover_M27865
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequenceOpenCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence_1 X}

theorem cover_top_map_comp_terminal (d : BlowupSequenceOpenCover k f s) (j : d.cover.I₀) :
    d.cover_top_map j ≫ (s.terminal_tower_map ≫ f) = (d.seq j).terminal_tower_map ≫ (d.cover.f j ≫ f) := by
  rw [← Category.assoc, d.cover_top_map_commutes j, Category.assoc]

private theorem smooth_app_top_of_cover {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (hg : AlgebraicGeometry.Smooth g) (i : 𝒲.I₀) :
    RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom) :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mp hg i

private theorem smooth_of_cover_app_top {A B : Scheme.{u}} [AlgebraicGeometry.IsAffine B]
    (g : A ⟶ B) (𝒲 : Scheme.OpenCover.{u, u} A)
    [∀ i, AlgebraicGeometry.IsAffine (𝒲.X i)]
    (h : ∀ i : 𝒲.I₀, RingHom.Smooth ((𝒲.f i ≫ g).appTop.hom)) :
    AlgebraicGeometry.Smooth g :=
  (AlgebraicGeometry.HasRingHomProperty.iff_of_source_openCover 𝒲).mpr h

private theorem smooth_cover_terminal_comp (d : BlowupSequenceOpenCover k f s) (j : d.cover.I₀) :
    AlgebraicGeometry.Smooth (d.cover_top_map j ≫ (s.terminal_tower_map ≫ f)) := by
  rw [d.cover_top_map_comp_terminal j]
  exact (d.morphism_compatibility j).1

private theorem smooth_cover_terminal_app_top (d : BlowupSequenceOpenCover k f s) (j : d.cover.I₀)
    (a : ((d.seq j).top.affineCover).I₀) :
    RingHom.Smooth (((((d.seq j).top.affineCover).f a ≫ d.cover_top_map j)
      ≫ (s.terminal_tower_map ≫ f)).appTop.hom) := by
  have h := smooth_app_top_of_cover (d.cover_top_map j ≫ (s.terminal_tower_map ≫ f))
    ((d.seq j).top.affineCover) (smooth_cover_terminal_comp d j) a
  rw [Category.assoc]
  exact h

theorem smooth_terminal_comp (d : BlowupSequenceOpenCover k f s) :
    AlgebraicGeometry.Smooth (s.terminal_tower_map ≫ f) := by
  have h_loc_19655 : ∀ i : (d.witt_root_open_cover.bind fun j => (d.witt_root_open_cover.X j).affineCover).I₀,
      AlgebraicGeometry.IsAffine
        ((d.witt_root_open_cover.bind fun j => (d.witt_root_open_cover.X j).affineCover).X i) := by
    rintro ⟨j, a⟩
    exact inferInstanceAs (AlgebraicGeometry.IsAffine (((d.witt_root_open_cover.X j).affineCover).X a))
  refine smooth_of_cover_app_top (s.terminal_tower_map ≫ f)
    (d.witt_root_open_cover.bind fun j => (d.witt_root_open_cover.X j).affineCover) ?_
  rintro ⟨j, a⟩
  exact smooth_cover_terminal_app_top d j a

end BlowupSequenceOpenCover

end SchemeGeometry_7

end
