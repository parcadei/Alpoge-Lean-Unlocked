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

def terminal_pullback_iso (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    ((pullback s.terminal_tower_map (d.cover.f i) : Scheme.{u}) ≅ (d.seq i).top) :=
  (pullbackSymmetry s.terminal_tower_map (d.cover.f i)).trans (d.local_top_pullback_iso i).symm

theorem terminal_map_local_eq_snd (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀) :
    (d.terminal_pullback_iso i).hom ≫ (d.seq i).terminal_tower_map = pullback.snd s.terminal_tower_map (d.cover.f i) := by
  rw [terminal_pullback_iso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← d.cover_terminal_map_eq_projection i, Iso.inv_hom_id_assoc]
  exact pullbackSymmetry_hom_comp_fst _ _

theorem proper_terminal_map (d : BlowupSequenceOpenCover k f s) : IsProper s.terminal_tower_map := by
  have key : ∀ i : d.cover.I₀, IsProper (d.seq i).terminal_tower_map := by
    intro i
    obtain ⟨-, h, -⟩ := d.morphism_compatibility i
    exact h
  obtain ⟨-, h2⟩ := (inferInstance :
    MorphismProperty.IsLocalAtTarget (@IsProper) Scheme.zariskiPrecoverage)
  refine h2 (R := d.cover.presieve₀) d.cover.mem₀ ?_
  intro U g _inst hg
  obtain ⟨i⟩ := hg
  rw [← d.terminal_map_local_eq_snd i]
  have := key i
  infer_instance

end BlowupSequenceOpenCover

end SchemeGeometry_7

end
