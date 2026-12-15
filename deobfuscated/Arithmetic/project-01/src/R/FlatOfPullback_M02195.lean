import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.TransitionIsBlowup_M98547
import R.IdealSheafConditionFlatComap_M77542
import R.IdealImageFlatBaseChange_M73430
import R.KernelFlatBaseChange_M04974
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry_7

abbrev blowup_stage_source {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence_1 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.fst g g) (t.structure_morphism_to_spec i)

abbrev blowup_stage_target {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence_1 W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.snd g g) (t.structure_morphism_to_spec i)

private theorem flat_of_pullback_1 {A B C D : Scheme.{u}} {p : A ⟶ B} {q : A ⟶ C}
    {f : B ⟶ D} {h : C ⟶ D} (H : IsPullback p q f h) [AlgebraicGeometry.Flat h] :
    AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) H.flip inferInstance

private theorem is_pullback_of_iso_source {P P' A B C : Scheme.{u}} {pf : P' ⟶ A} {zero_free_polydisc_iff_ring_bifiltration : P' ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (H : IsPullback pf zero_free_polydisc_iff_ring_bifiltration f g) (e : P ≅ P') :
    IsPullback (e.hom ≫ pf) (e.hom ≫ zero_free_polydisc_iff_ring_bifiltration) f g := by
  have E : IsPullback e.hom (e.hom ≫ zero_free_polydisc_iff_ring_bifiltration) zero_free_polydisc_iff_ring_bifiltration (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := E.paste_horiz H
  rwa [Category.id_comp] at h

theorem tower_product_flat_descent {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W) (n : ℕ) {X : Scheme.{u}} (π : X ⟶ Y)
    (γ : t.extend_by_product n ⟶ X) [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.QuasiCompact γ]
    (hsq : IsPullback γ (t.structure_morphism_to_spec n) π g)
    (e : blowup_stage_source g t n ≅ blowup_stage_target g t n)
    (h_exists_50 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.structure_morphism_to_spec n)
      = pullback.fst (pullback.fst g g) (t.structure_morphism_to_spec n))
    (h_arg_8641 : e.hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n) ≫ γ) :
    ((t.center n).map γ).comap γ = t.center n := by
  have h_loc_1236 : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n))
      (pullback.fst (pullback.fst g g) (t.structure_morphism_to_spec n)) (t.structure_morphism_to_spec n) (pullback.snd g g) := by
    have h := is_pullback_of_iso_source
      (IsPullback.of_hasPullback (pullback.snd g g) (t.structure_morphism_to_spec n)).flip e
    rwa [hbase] at h
  have ContainsSpecialLinear_1 := h_loc_1236.paste_vert (IsPullback.of_hasPullback g g).flip
  have h_exists_120 : pullback.fst (pullback.fst g g) (t.structure_morphism_to_spec n) ≫ pullback.fst g g
      = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n) ≫ t.structure_morphism_to_spec n := pullback.condition
  rw [h_exists_120, ← hsq.w] at ContainsSpecialLinear_1
  have comm : (e.hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n)) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n) ≫ γ := by
    rw [Category.assoc]
    exact h_arg_8641
  have key : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n))
      (pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n)) γ γ :=
    IsPullback.of_bot ContainsSpecialLinear_1 comm hsq
  refine comap_map_of_descent_1 γ key (t.center n) ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact h_exists_50

theorem exists_extension_morphism {W X : Scheme.{u}} {t : BlowupSequence_1 W} {n : ℕ}
    (hn : n < t.length) {γ : t.extend_by_product n ⟶ X} (exists_chain_preimage : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    ∃ q : t.extend_by_product (n + 1) ⟶ exists_extended_bound_model ((t.center n).map γ),
      q ≫ exists_extended_bound_model.proj ((t.center n).map γ) = t.transition_map n ≫ γ ∧
        IsPullback q (t.transition_map n) (exists_extended_bound_model.proj ((t.center n).map γ)) γ := by
  have := exists_chain_preimage
  have h' : ideal_morphism_condition (t.transition_map n) (((t.center n).map γ).comap γ) := by
    rw [hc]
    exact t.transition_is_blowup n hn
  exact (exists_extended_bound_model.projection_ideal_compatible ((t.center n).map γ)).exists_pullback_of_ideal_condition γ h'

def extended_tower_step {W X : Scheme.{u}} {t : BlowupSequence_1 W} {n : ℕ}
    (hn : n < t.length) {γ : t.extend_by_product n ⟶ X} (exists_chain_preimage : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    t.extend_by_product (n + 1) ⟶ exists_extended_bound_model ((t.center n).map γ) :=
  (exists_extension_morphism hn exists_chain_preimage hc).choose

theorem blowup_projection_commutes {W X : Scheme.{u}} {t : BlowupSequence_1 W} {n : ℕ}
    (hn : n < t.length) {γ : t.extend_by_product n ⟶ X} (exists_chain_preimage : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    extended_tower_step hn exists_chain_preimage hc ≫ exists_extended_bound_model.proj ((t.center n).map γ) = t.transition_map n ≫ γ :=
  (exists_extension_morphism hn exists_chain_preimage hc).choose_spec.1

theorem extension_square_is_pullback {W X : Scheme.{u}} {t : BlowupSequence_1 W} {n : ℕ}
    (hn : n < t.length) {γ : t.extend_by_product n ⟶ X} (exists_chain_preimage : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    IsPullback (extended_tower_step hn exists_chain_preimage hc) (t.transition_map n)
      (exists_extended_bound_model.proj ((t.center n).map γ)) γ :=
  (exists_extension_morphism hn exists_chain_preimage hc).choose_spec.2

theorem tower_center_pullback_square {W Y X : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence_1 W)
    {n : ℕ} (hn : n < t.length) (π : X ⟶ Y) {γ : t.extend_by_product n ⟶ X}
    (exists_chain_preimage : AlgebraicGeometry.Flat γ) (hc : ((t.center n).map γ).comap γ = t.center n)
    (hsq : IsPullback γ (t.structure_morphism_to_spec n) π g) :
    IsPullback (extended_tower_step hn exists_chain_preimage hc) (t.structure_morphism_to_spec (n + 1))
      (exists_extended_bound_model.proj ((t.center n).map γ) ≫ π) g := by
  have h := (extension_square_is_pullback hn exists_chain_preimage hc).paste_vert hsq
  rwa [← t.structure_morphism_succ_1 n] at h

theorem tower_center_flat_descent {W Y X : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W) {n : ℕ} (hn : n < t.length) (π : X ⟶ Y)
    {γ : t.extend_by_product n ⟶ X} (exists_chain_preimage : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n)
    (h_arg_8182 : IsPullback γ (t.structure_morphism_to_spec n) π g)
    (e : blowup_stage_source g t n ≅ blowup_stage_target g t n)
    (e' : blowup_stage_source g t (n + 1) ≅ blowup_stage_target g t (n + 1))
    (hee : e'.hom ≫ t.pullback_transition (pullback.snd g g) (Nat.le_succ n)
      = t.pullback_transition (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (h_arg_8641 : e.hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n) ≫ γ) :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec (n + 1)) ≫ extended_tower_step hn exists_chain_preimage hc
      = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec (n + 1)) ≫ extended_tower_step hn exists_chain_preimage hc := by
  have := exists_chain_preimage
  have hfst : AlgebraicGeometry.Flat (pullback.fst g g) :=
    flat_of_pullback_1 (IsPullback.of_hasPullback g g)
  have hdc : AlgebraicGeometry.Flat (extended_tower_step hn exists_chain_preimage hc) :=
    flat_of_pullback_1 (extension_square_is_pullback hn exists_chain_preimage hc)
  have h_loc_12098 : pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec (n + 1)) ≫ t.transition_map n
      = t.pullback_transition (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n) :=
    (t.pullback_snd_descend (pullback.fst g g) (Nat.le_succ n)).symm
  have h_loc_24404 : pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec (n + 1)) ≫ t.transition_map n
      = t.pullback_transition (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n) :=
    (t.pullback_snd_descend (pullback.snd g g) (Nat.le_succ n)).symm
  have h_loc_2129 : pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec (n + 1)) ≫ t.transition_map n ≫ γ
      = t.pullback_transition (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, h_loc_12098]
  have h_loc_18545 : pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec (n + 1)) ≫ t.transition_map n ≫ γ
      = t.pullback_transition (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, h_loc_24404]
  have hk : ideal_sheaf_condition_3 (((t.center n).map γ).comap
      (pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec (n + 1)) ≫
        extended_tower_step hn exists_chain_preimage hc ≫ exists_extended_bound_model.proj ((t.center n).map γ))) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact ideal_sheaf_condition_3.ideal_sheaf_condition_flat_comap
      (ideal_sheaf_condition_3.ideal_sheaf_condition_flat_comap (exists_extended_bound_model.projection_ideal_compatible ((t.center n).map γ)).1
        (extended_tower_step hn exists_chain_preimage hc)) _
  refine ideal_morphism_condition.lift_unique_1 (exists_extended_bound_model.projection_ideal_compatible ((t.center n).map γ)) hk ?_ ?_
  · simp only [Category.assoc]
    rw [blowup_projection_commutes hn exists_chain_preimage hc, h_loc_18545, h_loc_2129, ← Category.assoc, hee,
      Category.assoc, h_arg_8641]
  · rw [Category.assoc]

structure BlowupComparisonData {W Y : Scheme.{u}} (g : W ⟶ Y) (t : BlowupSequence_1 W) (n : ℕ)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.extend_by_product n ⟶ X)
    (e' : blowup_stage_source g t (n + 1) ≅ blowup_stage_target g t (n + 1)) where
  total : Scheme.{u}
  projection_1 : total ⟶ Y
  down : total ⟶ X
  stage_ideal_sheaf_1 : X.IdealSheafData
  extension_morphism : t.extend_by_product (n + 1) ⟶ total
  comap_eq_center : stage_ideal_sheaf_1.comap γ = t.center n
  down_center_condition : ideal_morphism_condition down stage_ideal_sheaf_1
  mul_eq_smul_one_comm : extension_morphism ≫ down = t.transition_map n ≫ γ
  transition_is_pullback : IsPullback extension_morphism (t.transition_map n) down γ
  structure_is_pullback : IsPullback extension_morphism (t.structure_morphism_to_spec (n + 1)) projection_1 g
  pullback_snd_comp :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec (n + 1)) ≫ extension_morphism
      = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec (n + 1)) ≫ extension_morphism
  factor_through_projection : projection_1 = down ≫ π

def pullback_blowup_step {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : BlowupSequence_1 W) {n : ℕ} (hn : n < t.length)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.extend_by_product n ⟶ X)
    (hsq : IsPullback γ (t.structure_morphism_to_spec n) π g)
    (e : blowup_stage_source g t n ≅ blowup_stage_target g t n)
    (e' : blowup_stage_source g t (n + 1) ≅ blowup_stage_target g t (n + 1))
    (hee : e'.hom ≫ t.pullback_transition (pullback.snd g g) (Nat.le_succ n)
      = t.pullback_transition (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (h_exists_50 : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.structure_morphism_to_spec n)
      = pullback.fst (pullback.fst g g) (t.structure_morphism_to_spec n))
    (h_arg_8641 : e.hom ≫ pullback.snd (pullback.snd g g) (t.structure_morphism_to_spec n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.structure_morphism_to_spec n) ≫ γ) :
    BlowupComparisonData g t n π γ e' :=
  haveI hfl : AlgebraicGeometry.Flat γ := flat_of_pullback_1 hsq
  haveI h_arg_129 : AlgebraicGeometry.QuasiCompact γ := quasi_compact_of_pullback hsq.flip
  have hc : ((t.center n).map γ).comap γ = t.center n :=
    tower_product_flat_descent g t n π γ hsq e h_exists_50 hbase h_arg_8641
  { total := exists_extended_bound_model ((t.center n).map γ)
    projection_1 := exists_extended_bound_model.proj ((t.center n).map γ) ≫ π
    down := exists_extended_bound_model.proj ((t.center n).map γ)
    stage_ideal_sheaf_1 := (t.center n).map γ
    extension_morphism := extended_tower_step hn hfl hc
    comap_eq_center := hc
    down_center_condition := exists_extended_bound_model.projection_ideal_compatible ((t.center n).map γ)
    mul_eq_smul_one_comm := blowup_projection_commutes hn hfl hc
    transition_is_pullback := extension_square_is_pullback hn hfl hc
    structure_is_pullback := tower_center_pullback_square g t hn π hfl hc hsq
    pullback_snd_comp := tower_center_flat_descent g t hn π hfl hc hsq e e' hee h_arg_8641
    factor_through_projection := rfl }

end SchemeGeometry_7
