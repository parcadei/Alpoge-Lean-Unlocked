import Mathlib
import R.BlowupSequenceOpenCover_M27865
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequenceOpenCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence_1 X}

theorem terminal_smooth_preimage_condition (d : BlowupSequenceOpenCover k f s) :
    Dense ((s.terminal_tower_map ⁻¹ᵁ f.smoothLocus : TopologicalSpace.Opens ↥(s.top)) : Set ↥(s.top)) := by
  rw [dense_iff_inter_open]
  intro V hV h_ne_zero_681
  obtain ⟨x, hxV⟩ := h_ne_zero_681
  obtain ⟨i, y, hy⟩ := d.cover_top_jointly_surjective_1 x
  have hres := (d.morphism_compatibility i).2.2.2.1
  have hW : IsOpen (((d.cover_top_map i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) :=
    ((d.cover_top_map i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top))).2
  have h_loc_1835 : y ∈ (((d.cover_top_map i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) := by
    show (d.cover_top_map i).base y ∈ V
    rw [hy]
    exact hxV
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ := dense_iff_inter_open.mp hres _ hW ⟨y, h_loc_1835⟩
  refine ⟨(d.cover_top_map i).base z, coordinate_height_bound_one, ?_⟩
  have hmem : ((d.seq i).terminal_tower_map).base z ∈ (d.cover.f i) ⁻¹ᵁ f.smoothLocus := by
    rw [d.smooth_locus_open_cover i]
    exact hz2
  have hbase : (s.terminal_tower_map).base ((d.cover_top_map i).base z)
      = (d.cover.f i).base (((d.seq i).terminal_tower_map).base z) := by
    have h := congrArg (fun m : (d.seq i).top ⟶ X => m.base z) (d.cover_top_map_commutes i)
    simpa using h
  show (s.terminal_tower_map).base ((d.cover_top_map i).base z) ∈ f.smoothLocus
  rw [hbase]
  exact hmem

end BlowupSequenceOpenCover

end SchemeGeometry_7

end
