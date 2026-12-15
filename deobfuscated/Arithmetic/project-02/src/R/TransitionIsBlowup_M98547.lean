import Mathlib
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace SchemeGeometry_7.BlowupSequence_1

variable {X : Scheme.{u}}

theorem descend_eq_tower_map (s : BlowupSequence_1 X) {i i' : ℕ} (h : i ≤ i') :
    s.exists_prime_le_of_derivative_det_not_mem h = s.tower_1.map (homOfLE h).op := rfl

theorem transition_comp_1 (s : BlowupSequence_1 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    s.exists_prime_le_of_derivative_det_not_mem hjl ≫ s.exists_prime_le_of_derivative_det_not_mem hij = s.exists_prime_le_of_derivative_det_not_mem (hij.trans hjl) :=
  (s.tower_1.map_comp (homOfLE hjl).op (homOfLE hij).op).symm

theorem tower_transition_self (s : BlowupSequence_1 X) {i : ℕ} (h : i ≤ i) : s.exists_prime_le_of_derivative_det_not_mem h = 𝟙 (s.extend_by_product i) := by
  rw [descend_eq_tower_map, show (homOfLE h).op = 𝟙 (op i) from rfl, s.tower_1.map_id]

theorem transition_map_eq_descend (s : BlowupSequence_1 X) (i : ℕ) :
    s.transition_map i = s.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ i) := rfl

theorem transition_is_blowup (s : BlowupSequence_1 X) (i : ℕ) (h : i < s.length) :
    ideal_morphism_condition (s.transition_map i) (s.center i) := s.boundary_lt_eq i h

theorem structure_morphism_eq_descend (s : BlowupSequence_1 X) (i : ℕ) :
    s.structure_morphism_to_spec i = s.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) ≫ s.isoZero.hom := rfl

theorem structure_morphism_zero (s : BlowupSequence_1 X) : s.structure_morphism_to_spec 0 = s.isoZero.hom := by
  rw [structure_morphism_eq_descend, s.tower_transition_self, Category.id_comp]

theorem structure_morphism_succ_1 (s : BlowupSequence_1 X) (i : ℕ) :
    s.structure_morphism_to_spec (i + 1) = s.transition_map i ≫ s.structure_morphism_to_spec i := by
  rw [transition_map_eq_descend]
  exact (s.transition_comp_structure_morphism (Nat.le_succ i)).symm

theorem terminal_tower_map_eq_structure_morphism (s : BlowupSequence_1 X) : s.terminal_tower_map = s.structure_morphism_to_spec s.length := rfl

theorem pullback_first_projection_compatibility (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullback_transition φ h ≫ pullback.fst φ (s.structure_morphism_to_spec i) = pullback.fst φ (s.structure_morphism_to_spec i') :=
  Eq.trans (pullback.lift_fst _ _ _) (Category.comp_id _)

theorem pullback_snd_descend (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullback_transition φ h ≫ pullback.snd φ (s.structure_morphism_to_spec i)
      = pullback.snd φ (s.structure_morphism_to_spec i') ≫ s.exists_prime_le_of_derivative_det_not_mem h :=
  pullback.lift_snd _ _ _

end SchemeGeometry_7.BlowupSequence_1
