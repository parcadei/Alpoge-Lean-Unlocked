import Mathlib
import R.BlowupSequenceOpenCover_M27865
import R.ResolutionIffForallReduced_M57058
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry_7

namespace BlowupSequenceOpenCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence_1 X}

private theorem comp_base_apply_1 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (z : ↥A) :
    (a ≫ b).base z = b.base (a.base z) := by
  simp

private theorem iso_hom_inv_base_apply {A B : Scheme.{u}} (e : A ≅ B) (z : ↥B) :
    e.hom.base (e.inv.base z) = z := by
  rw [← comp_base_apply_1, e.inv_hom_id]
  simp

private theorem mem_support_comap_of_mem_support {Z W : Scheme.{u}} (g : Z ⟶ W) (I : W.IdealSheafData)
    (z : ↥Z) (hz : g.base z ∈ I.support) : z ∈ (I.comap g).support := by
  rw [Scheme.IdealSheafData.support_comap]
  exact hz

theorem nonsmooth_locus_condition (d : BlowupSequenceOpenCover k f s) :
    s.blowup_over_subset ((nonsmooth_locus f : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  intro i hi x hx
  obtain ⟨i₀, u, hu⟩ : ∃ (i₀ : d.cover.I₀) (u : ↥(d.cover.X i₀)),
      (d.cover.f i₀).base u = (s.structure_morphism_to_spec i).base x := by
    obtain ⟨u, hu⟩ := d.cover.covers ((s.structure_morphism_to_spec i).base x)
    exact ⟨d.cover.idx ((s.structure_morphism_to_spec i).base x), u, hu⟩
  obtain ⟨w, hw1, exists_norm_reduction⟩ := Scheme.Pullback.exists_preimage_pullback u x hu
  have h_loc_3062 : (pullback.fst (d.cover.f i₀) (s.structure_morphism_to_spec i)).base w = u := hw1
  have h_loc_6067 : (pullback.snd (d.cover.f i₀) (s.structure_morphism_to_spec i)).base w = x := exists_norm_reduction
  have hws : w ∈ ((s.center i).comap (pullback.snd (d.cover.f i₀) (s.structure_morphism_to_spec i))).support := by
    refine mem_support_comap_of_mem_support _ _ _ ?_
    rw [h_loc_6067]
    exact hx
  obtain ⟨l, hl, hr⟩ := (d.cover_center_support i₀ i hi).2 ⟨w, hws⟩
  subst hr
  have ht : ((d.local_stage_eq_pullback i₀ l hl.le).inv.base w) ∈ ((d.seq i₀).center l).support := by
    rw [d.reindexed_center_comap i₀ l hl]
    refine mem_support_comap_of_mem_support _ _ _ ?_
    rw [comp_base_apply_1, iso_hom_inv_base_apply, h_loc_6067]
    exact hx
  have key : ((d.seq i₀).structure_morphism_to_spec l).base ((d.local_stage_eq_pullback i₀ l hl.le).inv.base w)
      = (pullback.fst (d.cover.f i₀) (s.structure_morphism_to_spec (d.exists_integral_reindexing i₀ l))).base w := by
    rw [← d.reindexed_structure_morphism i₀ l hl.le, comp_base_apply_1, iso_hom_inv_base_apply]
  have hres := d.morphism_compatibility i₀
  unfold SchemeGeometry_7.admissible_blowup_sequence at hres
  obtain ⟨-, -, -, -, hC, -⟩ := hres
  have h_le_350 : ((d.seq i₀).structure_morphism_to_spec l).base ((d.local_stage_eq_pullback i₀ l hl.le).inv.base w) ∈
      ((nonsmooth_locus (d.cover.f i₀ ≫ f) : TopologicalSpace.Closeds ↥(d.cover.X i₀)) :
        Set ↥(d.cover.X i₀)) := hC l hl _ ht
  rw [← d.nonsmooth_locus_on_cover i₀] at h_le_350
  have hfin : (d.cover.f i₀).base
      (((d.seq i₀).structure_morphism_to_spec l).base ((d.local_stage_eq_pullback i₀ l hl.le).inv.base w)) ∈
      ((nonsmooth_locus f : TopologicalSpace.Closeds ↥X) : Set ↥X) := h_le_350
  show (s.structure_morphism_to_spec (d.exists_integral_reindexing i₀ l)).base x ∈
    ((nonsmooth_locus f : TopologicalSpace.Closeds ↥X) : Set ↥X)
  rw [← hu, ← h_loc_3062, ← key]
  exact hfin

end BlowupSequenceOpenCover

end SchemeGeometry_7
