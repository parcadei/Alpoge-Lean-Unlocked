import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.ExistsAlgebraicallyClosedLift_M27521
import R.TransitionIsBlowup_M98547
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemeGeometry_7

private theorem is_iso_restrict_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Opens)
    (h1 : IsIso (f ∣_ (g ⁻¹ᵁ V))) (h2 : IsIso (g ∣_ V)) : IsIso ((f ≫ g) ∣_ V) := by
  have := h1
  have := h2
  have h : IsIso (f ∣_ (g ⁻¹ᵁ V) ≫ g ∣_ V) := inferInstance
  rw [morphismRestrict_comp]
  exact h

private theorem is_iso_restrict_tower_projection {X : Scheme.{u}} (s : BlowupSequence_1 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.blowup_over_subset S)
    (i : ℕ) (hi : i ≤ s.length) :
    IsIso (s.structure_morphism_to_spec i ∣_ U) := by
  revert hi
  induction i with
  | zero =>
    intro _
    show IsIso (s.structure_morphism_to_spec 0 ∣_ U)
    have h0 : (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0).op = 𝟙 (op (0 : ℕ)) := rfl
    have : IsIso (s.structure_morphism_to_spec 0) := by
      rw [BlowupSequence_1.structure_morphism_eq_descend, BlowupSequence_1.descend_eq_tower_map, h0, CategoryTheory.Functor.map_id,
        Category.id_comp]
      infer_instance
    infer_instance
  | succ i ih =>
    intro hi
    have hi' : i < s.length := hi
    have h2 : IsIso (s.structure_morphism_to_spec i ∣_ U) := ih (Nat.le_of_succ_le hi)
    have hcomp : s.transition_map i ≫ s.structure_morphism_to_spec i = s.structure_morphism_to_spec (i + 1) :=
      s.transition_comp_structure_morphism (Nat.le_succ i)
    have hb : ideal_morphism_condition (s.transition_map i) (s.center i) := s.transition_is_blowup i hi'
    have hres := hb.exists_algebraically_closed_lift (s.structure_morphism_to_spec i ⁻¹ᵁ U)
    have htop : (s.center i).comap (s.structure_morphism_to_spec i ⁻¹ᵁ U).ι = ⊤ := by
      apply comap_eq_top_of_avoids_support_1
      intro x hx
      have h1 := hs i hi' ((s.structure_morphism_to_spec i ⁻¹ᵁ U).ι.base x) hx
      have hxV : (s.structure_morphism_to_spec i ⁻¹ᵁ U).ι.base x
          ∈ ((s.structure_morphism_to_spec i ⁻¹ᵁ U : (s.extend_by_product i).Opens) : Set (s.extend_by_product i)) := by
        rw [← Scheme.Opens.range_ι]
        exact Set.mem_range_self x
      have h2' : (s.structure_morphism_to_spec i).base ((s.structure_morphism_to_spec i ⁻¹ᵁ U).ι.base x) ∈ (U : Set X) := hxV
      exact Set.disjoint_left.mp hU h2' h1
    rw [htop] at hres
    have h1 : IsIso (s.transition_map i ∣_ (s.structure_morphism_to_spec i ⁻¹ᵁ U)) := hres.is_iso_of_top_ideal
    have key : IsIso ((s.transition_map i ≫ s.structure_morphism_to_spec i) ∣_ U) :=
      is_iso_restrict_comp (s.transition_map i) (s.structure_morphism_to_spec i) U h1 h2
    rw [hcomp] at key
    exact key

theorem is_iso_restrict_terminal_map {X : Scheme.{u}} (s : BlowupSequence_1 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.blowup_over_subset S) :
    IsIso (s.terminal_tower_map ∣_ U) := by
  rw [BlowupSequence_1.terminal_tower_map_eq_structure_morphism]
  exact is_iso_restrict_tower_projection s S U hU hs s.length le_rfl

theorem terminal_map_iso_on_smooth_locus {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFinitePresentation f] (s : BlowupSequence_1 X)
    (hs : s.blowup_over_subset ((nonsmooth_locus f : TopologicalSpace.Closeds X) : Set X)) :
    IsIso (s.terminal_tower_map ∣_ f.smoothLocus) := by
  refine is_iso_restrict_terminal_map s _ f.smoothLocus ?_ hs
  show Disjoint (f.smoothLocus : Set X) ((f.smoothLocus : Set X)ᶜ)
  exact disjoint_compl_right

end SchemeGeometry_7
