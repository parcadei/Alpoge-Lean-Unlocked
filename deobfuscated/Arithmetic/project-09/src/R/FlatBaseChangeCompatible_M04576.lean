import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.IdealSheafConditionFlatComap_M77542
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace SchemeGeometry_7

namespace BlowupSequence_1

variable {X : Scheme.{u}}

@[simp]
theorem transition_self_eq_identity (s : BlowupSequence_1 X) {i : ℕ} (h : i ≤ i) :
    s.exists_prime_le_of_derivative_det_not_mem h = 𝟙 (s.extend_by_product i) := by
  rw [s.descend_eq_tower_map, show ((homOfLE h).op : op i ⟶ op i) = 𝟙 (op i) from rfl, s.tower_1.map_id]

theorem iso_zero_inv_comp_structure (s : BlowupSequence_1 X) :
    s.isoZero.inv ≫ s.structure_morphism_to_spec 0 = 𝟙 X := by
  rw [s.structure_morphism_zero, s.isoZero.inv_hom_id]

theorem structure_comp_iso_zero_inv (s : BlowupSequence_1 X) :
    s.structure_morphism_to_spec 0 ≫ s.isoZero.inv = 𝟙 (s.extend_by_product 0) := by
  rw [s.structure_morphism_zero, s.isoZero.hom_inv_id]

instance inst_is_iso_structure_zero (s : BlowupSequence_1 X) : IsIso (s.structure_morphism_to_spec 0) := by
  rw [s.structure_morphism_zero]
  infer_instance

@[reassoc, simp]
theorem pullback_transition_fst (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullback_transition φ h ≫ pullback.fst φ (s.structure_morphism_to_spec i) = pullback.fst φ (s.structure_morphism_to_spec i') :=
  s.pullback_first_projection_compatibility φ h

@[reassoc, simp]
theorem pullback_transition_snd (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullback_transition φ h ≫ pullback.snd φ (s.structure_morphism_to_spec i) =
      pullback.snd φ (s.structure_morphism_to_spec i') ≫ s.exists_prime_le_of_derivative_det_not_mem h :=
  s.pullback_snd_descend φ h

private theorem pullback_transition_refl_1 (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a : ℕ} (h : a ≤ a) :
    s.pullback_transition φ h = 𝟙 (pullback φ (s.structure_morphism_to_spec a)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.pullback_first_projection_compatibility, Category.id_comp]
  · rw [s.pullback_snd_descend, s.transition_self_eq_identity, Category.comp_id, Category.id_comp]

private theorem pullback_transition_trans (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (hca : c ≤ a) :
    s.pullback_transition φ hca = s.pullback_transition φ hba ≫ s.pullback_transition φ hcb := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.pullback_first_projection_compatibility, Category.assoc, s.pullback_first_projection_compatibility, s.pullback_first_projection_compatibility]
  · rw [s.pullback_snd_descend, Category.assoc, s.pullback_snd_descend, ← Category.assoc,
      s.pullback_snd_descend, Category.assoc, s.transition_comp_1]

def base_change_sequence_functor (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj i := pullback φ (s.structure_morphism_to_spec i.unop)
  map {_ _} f := s.pullback_transition φ (leOfHom f.unop)
  map_id i := pullback_transition_refl_1 s φ (leOfHom (𝟙 i).unop)
  map_comp {_ _ _} f g :=
    pullback_transition_trans s φ (leOfHom f.unop) (leOfHom g.unop) (leOfHom (f ≫ g).unop)

@[simp]
theorem pullback_functor_obj (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    (s.base_change_sequence_functor φ).obj (op i) = pullback φ (s.structure_morphism_to_spec i) := rfl

@[simp]
theorem pullback_functor_map (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    (s.base_change_sequence_functor φ).map (homOfLE h).op = s.pullback_transition φ h := rfl

theorem is_iso_pullback_fst_zero (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.structure_morphism_to_spec 0)) := by
  have hcomm : (𝟙 X') ≫ φ = (φ ≫ inv (s.structure_morphism_to_spec 0)) ≫ s.structure_morphism_to_spec 0 := by
    simp
  refine ⟨pullback.lift (𝟙 X') (φ ≫ inv (s.structure_morphism_to_spec 0)) hcomm, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
        pullback.condition, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [pullback.lift_fst]

instance inst_is_iso_pullback_fst_zero (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.structure_morphism_to_spec 0)) :=
  s.is_iso_pullback_fst_zero φ

def pullback_zero_iso (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.base_change_sequence_functor φ).obj (op 0) ≅ X' :=
  @asIso Scheme.{u} _ _ _ (pullback.fst φ (s.structure_morphism_to_spec 0)) (s.is_iso_pullback_fst_zero φ)

@[simp]
theorem pullback_iso_zero_hom (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.pullback_zero_iso φ).hom = pullback.fst φ (s.structure_morphism_to_spec 0) := rfl

theorem pullback_transition_square_1 (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    IsPullback (pullback.snd φ (s.structure_morphism_to_spec (i + 1))) (s.pullback_transition φ (Nat.le_succ i))
      (s.transition_map i) (pullback.snd φ (s.structure_morphism_to_spec i)) := by
  have t : IsPullback (pullback.snd φ (s.structure_morphism_to_spec i)) (pullback.fst φ (s.structure_morphism_to_spec i))
      (s.structure_morphism_to_spec i) φ := (IsPullback.of_hasPullback φ (s.structure_morphism_to_spec i)).flip
  have hfst : s.pullback_transition φ (Nat.le_succ i) ≫ pullback.fst φ (s.structure_morphism_to_spec i)
      = pullback.fst φ (s.structure_morphism_to_spec (i + 1)) := s.pullback_first_projection_compatibility φ (Nat.le_succ i)
  have h_loc_4400 : s.transition_map i ≫ s.structure_morphism_to_spec i = s.structure_morphism_to_spec (i + 1) := by
    rw [s.transition_map_eq_descend, s.transition_comp_structure_morphism]
  have hsnd : pullback.snd φ (s.structure_morphism_to_spec (i + 1)) ≫ s.transition_map i
      = s.pullback_transition φ (Nat.le_succ i) ≫ pullback.snd φ (s.structure_morphism_to_spec i) := by
    rw [s.pullback_snd_descend, s.transition_map_eq_descend]
  have sq : IsPullback (pullback.snd φ (s.structure_morphism_to_spec (i + 1)))
      (s.pullback_transition φ (Nat.le_succ i) ≫ pullback.fst φ (s.structure_morphism_to_spec i))
      (s.transition_map i ≫ s.structure_morphism_to_spec i) φ := by
    rw [hfst, h_loc_4400]
    exact (IsPullback.of_hasPullback φ (s.structure_morphism_to_spec (i + 1))).flip
  exact sq.of_bot hsnd t

private theorem pullback_center_condition (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) (hi : i < s.length) :
    ideal_morphism_condition ((s.base_change_sequence_functor φ).map (homOfLE (Nat.le_succ i)).op)
      ((s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))) :=
  (s.transition_is_blowup i hi).ideal_morphism_condition_pullback (pullback.snd φ (s.structure_morphism_to_spec i))
    (s.pullback_transition_square_1 φ i)

def flat_pullback (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] :
    BlowupSequence_1 X' where
  length := s.length
  tower_1 := s.base_change_sequence_functor φ
  isoZero := s.pullback_zero_iso φ
  center i := (s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))
  boundary_lt_eq i hi := pullback_center_condition s φ i hi

@[simp]
theorem flat_pullback_length (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : (s.flat_pullback φ).length = s.length := rfl

@[simp]
theorem flat_pullback_obj (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flat_pullback φ).extend_by_product i = pullback φ (s.structure_morphism_to_spec i) := rfl

@[simp]
theorem flat_pullback_transition_map (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flat_pullback φ).transition_map i = s.pullback_transition φ (Nat.le_succ i) := rfl

@[simp]
theorem flat_pullback_iso_zero_hom (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] :
    (s.flat_pullback φ).isoZero.hom = pullback.fst φ (s.structure_morphism_to_spec 0) := rfl

@[simp]
theorem flat_pullback_center (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flat_pullback φ).center i = (s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i)) := rfl

end BlowupSequence_1

theorem flat_base_change_compatible {X X' : Scheme.{u}} (s : BlowupSequence_1 X) (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : scheme_data_compatible φ (s.flat_pullback φ) s := by
  refine ⟨rfl, fun i _ => pullback.snd φ (s.structure_morphism_to_spec i), ?_, ?_, ?_⟩
  · show pullback.snd φ (s.structure_morphism_to_spec 0) ≫ s.isoZero.hom
      = pullback.fst φ (s.structure_morphism_to_spec 0) ≫ φ
    rw [← s.structure_morphism_zero, pullback.condition]
  · intro i _
    exact s.pullback_transition_square_1 φ i
  · intro i _
    rfl

end SchemeGeometry_7
