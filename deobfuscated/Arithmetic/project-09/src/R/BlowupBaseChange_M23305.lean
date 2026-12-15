import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.FlatBaseChangeCompatible_M04576
import R.FlatOfPullback_M02195
import R.PlaneInterpolationBound_M40628
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry_7

private theorem base_change_tower_projection {X X' : Scheme.{u}} (s : BlowupSequence_1 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flat_pullback φ).structure_morphism_to_spec i = pullback.fst φ (s.structure_morphism_to_spec i) := by
  induction i with
  | zero =>
    rw [BlowupSequence_1.structure_morphism_zero, BlowupSequence_1.flat_pullback_iso_zero_hom]
  | succ n ih =>
    have hb : (s.flat_pullback φ).transition_map n ≫ (s.flat_pullback φ).structure_morphism_to_spec n
        = (s.flat_pullback φ).structure_morphism_to_spec (n + 1) := by
      rw [BlowupSequence_1.transition_map_eq_descend]
      exact BlowupSequence_1.transition_comp_structure_morphism _ _
    rw [← hb, ih, BlowupSequence_1.flat_pullback_transition_map]
    exact BlowupSequence_1.pullback_transition_fst s φ _

theorem BlowupSequence_1.base_change_stage_projection {X X' : Scheme.{u}} (s : BlowupSequence_1 X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.flat_pullback φ).structure_morphism_to_spec i
      = eqToHom (s.flat_pullback_obj φ i) ≫ pullback.fst φ (s.structure_morphism_to_spec i) := by
  rw [base_change_tower_projection]
  exact (Category.id_comp _).symm

structure BlowupBaseChange {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence_1 W) where
  iso : ∀ i : ℕ, i ≤ t.length → (blowup_stage_source g t i ≅ blowup_stage_target g t i)
  comp_fst : ∀ (i : ℕ) (hi : i ≤ t.length),
    (iso i hi).hom ≫ pullback.fst (pullback.snd g g) (t.structure_morphism_to_spec i)
      = pullback.fst (pullback.fst g g) (t.structure_morphism_to_spec i)
  comap_eq_center : ∀ (i : ℕ) (hi : i < t.length),
    ((t.center i).comap (pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec i))).comap
        (iso i hi.le).hom
      = (t.center i).comap (pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec i))
  comp_step : ∀ (i : ℕ) (hi : i < t.length),
    (iso (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ t.pullback_transition (pullback.snd g g) (Nat.le_succ i)
      = t.pullback_transition (pullback.fst g g) (Nat.le_succ i) ≫ (iso i hi.le).hom

private structure BlowupStageFactorization {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence_1 W)
    (D : BlowupBaseChange g t) (n : ℕ) where
  X : Scheme.{u}
  str : X ⟶ Y
  recursive_weight_bound : t.extend_by_product n ⟶ X
  hsq : n ≤ t.length → IsPullback recursive_weight_bound (t.structure_morphism_to_spec n) str g
  length_condition : ∀ hn : n ≤ t.length,
    (D.iso n hn).hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n) ≫ recursive_weight_bound
      = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n) ≫ recursive_weight_bound

private structure BlowupTowerStep {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence_1 W)
    (D : BlowupBaseChange g t) (n : ℕ) (P : BlowupStageFactorization g t D n) where
  next : BlowupStageFactorization g t D (n + 1)
  down : next.X ⟶ P.X
  exists_common_valuation_denominator : P.X.IdealSheafData
  ideal_condition_of_lt_length : n < t.length → ideal_morphism_condition down exists_common_valuation_denominator
  hpb : n < t.length → IsPullback next.recursive_weight_bound (t.transition_map n) down P.recursive_weight_bound
  center_eq_comap_1 : n < t.length → t.center n = exists_common_valuation_denominator.comap P.recursive_weight_bound

private def initial_blowup_factorization {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence_1 W)
    (D : BlowupBaseChange g t) : BlowupStageFactorization g t D 0 where
  X := Y
  str := 𝟙 Y
  recursive_weight_bound := t.structure_morphism_to_spec 0 ≫ g
  hsq := fun _ => (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  length_condition := fun h0 => by
    have c1 : pullback.fst (pullback.fst g g) (t.structure_morphism_to_spec 0) ≫ pullback.fst g g
        = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec 0) ≫ t.structure_morphism_to_spec 0 := pullback.condition
    have c2 : pullback.fst (pullback.snd g g) (t.structure_morphism_to_spec 0) ≫ pullback.snd g g
        = pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec 0) ≫ t.structure_morphism_to_spec 0 := pullback.condition
    have curve_point_vanishing_of_fiber_hypotheses : pullback.fst g g ≫ g = pullback.snd g g ≫ g := pullback.condition
    have hf := D.comp_fst 0 h0
    calc (D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec 0) ≫
          (t.structure_morphism_to_spec 0 ≫ g)
        = ((D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec 0) ≫
            t.structure_morphism_to_spec 0) ≫ g := by
          simp only [Category.assoc]
      _ = (pullback.fst (pullback.fst g g) (t.structure_morphism_to_spec 0) ≫ pullback.snd g g) ≫ g := by
          rw [← c2, ← Category.assoc, hf]
      _ = (pullback.fst (pullback.fst g g) (t.structure_morphism_to_spec 0) ≫ pullback.fst g g) ≫ g := by
          rw [Category.assoc, Category.assoc, curve_point_vanishing_of_fiber_hypotheses]
      _ = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec 0) ≫ (t.structure_morphism_to_spec 0 ≫ g) := by
          rw [c1, Category.assoc]

private def blowup_tower_step {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W) (D : BlowupBaseChange g t)
    (n : ℕ) (P : BlowupStageFactorization g t D n) : BlowupTowerStep g t D n P :=
  if hn : n < t.length then
    let S := pullback_blowup_step g t hn P.str P.recursive_weight_bound (P.hsq hn.le) (D.iso n hn.le)
      (D.iso (n + 1) (Nat.succ_le_of_lt hn)) (D.comp_step n hn) (D.comap_eq_center n hn)
      (D.comp_fst n hn.le) (P.length_condition hn.le)
    { next :=
        { X := S.total
          str := S.projection_1
          recursive_weight_bound := S.extension_morphism
          hsq := fun _ => S.structure_is_pullback
          length_condition := fun _ => S.pullback_snd_comp }
      down := S.down
      exists_common_valuation_denominator := S.stage_ideal_sheaf_1
      ideal_condition_of_lt_length := fun _ => S.down_center_condition
      hpb := fun _ => S.transition_is_pullback
      center_eq_comap_1 := fun _ => S.comap_eq_center.symm }
  else
    { next :=
        { X := t.extend_by_product (n + 1)
          str := t.structure_morphism_to_spec (n + 1) ≫ g
          recursive_weight_bound := 𝟙 (t.extend_by_product (n + 1))
          hsq := fun hle => absurd (Nat.lt_of_succ_le hle) hn
          length_condition := fun hle => absurd (Nat.lt_of_succ_le hle) hn }
      down := t.transition_map n ≫ P.recursive_weight_bound
      exists_common_valuation_denominator := ⊤
      ideal_condition_of_lt_length := fun hlt => absurd hlt hn
      hpb := fun hlt => absurd hlt hn
      center_eq_comap_1 := fun hlt => absurd hlt hn }

private def blowup_stage_factorization {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W) (D : BlowupBaseChange g t)
    (n : ℕ) : BlowupStageFactorization g t D n :=
  Nat.rec (motive := fun m => BlowupStageFactorization g t D m) (initial_blowup_factorization g t D)
    (fun m P => (blowup_tower_step g t D m P).next) n

private def base_change_stage {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W) (D : BlowupBaseChange g t)
    (n : ℕ) : Scheme.{u} :=
  (blowup_stage_factorization g t D n).X

private def base_change_transition {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W) (D : BlowupBaseChange g t)
    (n : ℕ) : base_change_stage g t D (n + 1) ⟶ base_change_stage g t D n :=
  (blowup_tower_step g t D n (blowup_stage_factorization g t D n)).down

private def base_change_tower {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W) (D : BlowupBaseChange g t) :
    ℕᵒᵖ ⥤ Scheme.{u} :=
  Functor.ofOpSequence (base_change_transition g t D)

private def base_changed_blowup_sequence {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W) (D : BlowupBaseChange g t) :
    BlowupSequence_1 Y where
  length := t.length
  tower_1 := base_change_tower g t D
  isoZero := Iso.refl Y
  center := fun i => (blowup_tower_step g t D i (blowup_stage_factorization g t D i)).exists_common_valuation_denominator
  boundary_lt_eq := fun i hi => by
    have is_unit_of_matrix_base_change : (base_change_tower g t D).map (homOfLE (Nat.le_succ i)).op = base_change_transition g t D i :=
      Functor.ofOpSequence_map_homOfLE_succ (base_change_transition g t D) i
    rw [is_unit_of_matrix_base_change]
    exact (blowup_tower_step g t D i (blowup_stage_factorization g t D i)).ideal_condition_of_lt_length hi

private theorem exists_compatible_blowup_sequence {W Y : Scheme.{u}} (g : W ⟶ Y)
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W)
    (D : BlowupBaseChange g t) : ∃ s : BlowupSequence_1 Y, scheme_data_compatible g t s := by
  refine ⟨base_changed_blowup_sequence g t D, rfl, fun i _ => (blowup_stage_factorization g t D i).recursive_weight_bound, ?_, ?_, ?_⟩
  · show (blowup_stage_factorization g t D 0).recursive_weight_bound ≫ (base_changed_blowup_sequence g t D).isoZero.hom = t.isoZero.hom ≫ g
    have h0 : (blowup_stage_factorization g t D 0).recursive_weight_bound = t.structure_morphism_to_spec 0 ≫ g := rfl
    rw [h0, BlowupSequence_1.structure_morphism_zero]
    exact Category.comp_id _
  · intro i hi
    have is_unit_of_matrix_base_change : (base_changed_blowup_sequence g t D).transition_map i = base_change_transition g t D i := by
      rw [BlowupSequence_1.transition_map_eq_descend, BlowupSequence_1.descend_eq_tower_map]
      exact Functor.ofOpSequence_map_homOfLE_succ (base_change_transition g t D) i
    rw [is_unit_of_matrix_base_change]
    exact (blowup_tower_step g t D i (blowup_stage_factorization g t D i)).hpb hi
  · intro i hi
    exact (blowup_tower_step g t D i (blowup_stage_factorization g t D i)).center_eq_comap_1 hi

theorem exists_blowup_sequence_descent {W Y : Scheme.{u}}
    (g : W ⟶ Y) [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W)
    (h : (t.flat_pullback (pullback.fst g g)).isomorphic_blowup_sequences (t.flat_pullback (pullback.snd g g))) :
    ∃ s : BlowupSequence_1 Y, scheme_data_compatible g t s := by
  obtain ⟨-, e, house_zero_2, exists_square_parameter_configuration, center_eq_comap_1⟩ := h
  have mul_map_div_of_fixed : (t.flat_pullback (pullback.fst g g)).length = t.length :=
    t.flat_pullback_length (pullback.fst g g)
  refine exists_compatible_blowup_sequence g t
    { iso := fun i hi => e i (by rw [mul_map_div_of_fixed]; exact hi)
      comp_fst := ?_
      comap_eq_center := ?_
      comp_step := ?_ }
  · intro i hi
    have key := BlowupSequence_1.extended_sequence_iso_compatibility (t.flat_pullback (pullback.fst g g))
      (t.flat_pullback (pullback.snd g g)) _ e exists_square_parameter_configuration house_zero_2 i (by rw [mul_map_div_of_fixed]; exact hi)
    rw [base_change_tower_projection, base_change_tower_projection] at key
    exact key
  · intro i hi
    have key := center_eq_comap_1 i (by rw [mul_map_div_of_fixed]; exact hi)
    rw [BlowupSequence_1.flat_pullback_center, BlowupSequence_1.flat_pullback_center] at key
    exact key
  · intro i hi
    have key := exists_square_parameter_configuration i (by rw [mul_map_div_of_fixed]; exact hi)
    rw [BlowupSequence_1.flat_pullback_transition_map, BlowupSequence_1.flat_pullback_transition_map] at key
    exact key

end SchemeGeometry_7
