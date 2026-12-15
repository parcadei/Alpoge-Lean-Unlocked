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

theorem cover_terminal_square (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    IsPullback (d.cover_top_map i) ((d.seq i).terminal_tower_map) s.terminal_tower_map (d.cover.f i) := by
  have hsq : CommSq ((d.seq i).terminal_tower_map) (d.cover_top_map i) (d.cover.f i) s.terminal_tower_map :=
    ⟨(d.cover_top_map_commutes i).symm⟩
  have h : IsPullback ((d.seq i).terminal_tower_map) (d.cover_top_map i) (d.cover.f i) s.terminal_tower_map :=
    IsPullback.of_iso_pullback hsq (d.local_top_pullback_iso i) (d.cover_terminal_map_eq_projection i)
      (d.cover_top_map_eq_comp i).symm
  exact h.flip

private theorem smooth_locus_cover_square (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    IsIso (pullback.snd (s.terminal_tower_map ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
  have hp := isPullback_morphismRestrict s.terminal_tower_map f.smoothLocus
  have hc := isPullback_morphismRestrict (d.cover.f i) f.smoothLocus
  have ht := isPullback_morphismRestrict ((d.seq i).terminal_tower_map) (d.cover.f i ⁻¹ᵁ f.smoothLocus)
  have h_loc_15676 := ht.paste_vert (d.cover_terminal_square i).flip
  have hw : (((d.seq i).terminal_tower_map ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) ≫
        (d.cover.f i ∣_ f.smoothLocus)) ≫ f.smoothLocus.ι
      = ((((d.seq i).terminal_tower_map ⁻¹ᵁ (d.cover.f i ⁻¹ᵁ f.smoothLocus)).ι) ≫ d.cover_top_map i)
        ≫ s.terminal_tower_map := by
    rw [Category.assoc, hc.w]
    exact h_loc_15676.w
  have hsq : IsPullback ((d.seq i).terminal_tower_map ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus))
      (hp.lift _ _ hw) (d.cover.f i ∣_ f.smoothLocus) (s.terminal_tower_map ∣_ f.smoothLocus) := by
    refine IsPullback.of_bot ?_ ?_ hp
    · rw [hp.lift_snd, hc.w]
      exact h_loc_15676
    · rw [hp.lift_fst]
  have hiso : IsIso ((d.seq i).terminal_tower_map ∣_ (d.cover.f i ⁻¹ᵁ f.smoothLocus)) := by
    rw [d.smooth_locus_open_cover i]
    exact (d.morphism_compatibility i).2.2.1
  have hcomp : IsIso (hsq.flip.isoPullback.hom ≫
      pullback.snd (s.terminal_tower_map ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus)) := by
    rw [hsq.flip.isoPullback_hom_snd]
    exact hiso
  exact IsIso.of_isIso_comp_left hsq.flip.isoPullback.hom
    (pullback.snd (s.terminal_tower_map ∣_ f.smoothLocus) (d.cover.f i ∣_ f.smoothLocus))

private theorem smooth_locus_cover_surjective (d : BlowupSequenceOpenCover k f s) :
    ∀ x : ↥(f.smoothLocus.toScheme), ∃ (i : d.cover.I₀)
      (y : ↥((d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)),
        (d.cover.f i ∣_ f.smoothLocus) y = x := by
  intro x
  have hsup : (⨆ i, (d.cover.f i).opensRange) = ⊤ := d.cover.iSup_opensRange
  have hx : (x.1 : ↥X) ∈ (⨆ i, (d.cover.f i).opensRange : X.Opens) := by
    rw [hsup]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hi' : (x.1 : ↥X) ∈ Set.range (d.cover.f i).base := hi
  obtain ⟨y₀, hy₀⟩ := hi'
  have hmem : y₀ ∈ (d.cover.f i ⁻¹ᵁ f.smoothLocus) := by
    show (d.cover.f i).base y₀ ∈ f.smoothLocus
    rw [hy₀]
    exact x.2
  refine ⟨i, ⟨y₀, hmem⟩, ?_⟩
  have h2 := congrFun (morphismRestrict_base (d.cover.f i) f.smoothLocus) ⟨y₀, hmem⟩
  refine h2.trans (Subtype.ext ?_)
  exact hy₀

private def smooth_locus_cover (d : BlowupSequenceOpenCover k f s) :
    Scheme.OpenCover.{u, u} (f.smoothLocus.toScheme) :=
  Scheme.Cover.mkOfCovers d.cover.I₀
    (fun i => (d.cover.f i ⁻¹ᵁ f.smoothLocus).toScheme)
    (fun i => d.cover.f i ∣_ f.smoothLocus)
    (smooth_locus_cover_surjective d)
    (fun i => show IsOpenImmersion (d.cover.f i ∣_ f.smoothLocus) from inferInstance)

theorem iso_terminal_map_on_smooth_locus (d : BlowupSequenceOpenCover k f s) :
    IsIso (s.terminal_tower_map ∣_ f.smoothLocus) := by
  have hh : ∀ i : d.cover.I₀, MorphismProperty.isomorphisms Scheme.{u}
      (Scheme.Cover.pullbackHom (smooth_locus_cover d) (s.terminal_tower_map ∣_ f.smoothLocus) i) := by
    intro i
    exact smooth_locus_cover_square d i
  have key : MorphismProperty.isomorphisms Scheme.{u} (s.terminal_tower_map ∣_ f.smoothLocus) :=
    IsZariskiLocalAtTarget.of_openCover (smooth_locus_cover d) hh
  exact key

end BlowupSequenceOpenCover

end SchemeGeometry_7

end
