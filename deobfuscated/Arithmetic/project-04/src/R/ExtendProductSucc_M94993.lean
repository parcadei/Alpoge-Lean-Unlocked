import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M49707
import R.ContDiffClmApplyOfContDiff_M10244
import R.ExistsPrimeLeOfDerivativeDetNotMem_M16430
import R.SchemeTowerOver_M88987
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace ReindexedSchemeTowerMap

variable {X X' : Scheme.{u}}

def lift_index_map (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (n + 1) => f n + 1

@[simp] theorem reindex_zero (f : ℕ → ℕ) : lift_index_map f 0 = 0 := rfl

@[simp] theorem shift_index_succ (f : ℕ → ℕ) (n : ℕ) : lift_index_map f (n + 1) = f n + 1 := rfl

def reindex_sequence (f : ℕ → ℕ) : ℕ → ℕ := fun j => f j + 1

@[simp] theorem reindex_sequence_apply (f : ℕ → ℕ) (j : ℕ) : reindex_sequence f j = f j + 1 := rfl

private theorem extended_tower_zero (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z)
    (d : SchemeTowerOver X) : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.extend_by_product 0 = X :=
  (SchemeTowerOver.tower_of_centers_obj_1 (SchemeTowerOver.extend_tower_map Z int_109 d) 0).trans
    (SchemeTowerOver.extend_tower_obj_zero Z int_109 d)

private theorem extend_product_succ (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z)
    (d : SchemeTowerOver X) (n : ℕ) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.extend_by_product (n + 1) = d.blowup_sequence_of_tower_with_centers.extend_by_product n :=
  (SchemeTowerOver.tower_of_centers_obj_1 (SchemeTowerOver.extend_tower_map Z int_109 d) (n + 1)).trans
    ((SchemeTowerOver.extend_tower_obj_succ Z int_109 d n).trans (SchemeTowerOver.tower_of_centers_obj_1 d n).symm)

private theorem center_tower_length_successor (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z)
    (d : SchemeTowerOver X) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length = d.blowup_sequence_of_tower_with_centers.length + 1 := by
  rw [SchemeTowerOver.scheme_tower_of_centers_length, SchemeTowerOver.extend_tower_length, SchemeTowerOver.scheme_tower_of_centers_length]

private theorem le_length_of_succ_le_extended (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z)
    (d : SchemeTowerOver X) (n : ℕ)
    (h : n + 1 ≤ (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length) : n ≤ d.blowup_sequence_of_tower_with_centers.length := by
  rw [center_tower_length_successor] at h
  omega

private def tower_map_ideal_condition {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) :
    ∀ j : ℕ, j ≤ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length →
      ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.extend_by_product j ⟶
        (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.extend_by_product (lift_index_map c.idx j))
  | 0, _ =>
      eqToHom (extended_tower_zero (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (extended_tower_zero Z int_109 d).symm
  | (n + 1), h =>
      eqToHom (extend_product_succ (Z.comap φ) hZ' d' n) ≫
        c.map n (le_length_of_succ_le_extended (Z.comap φ) hZ' d' n h) ≫
        eqToHom (extend_product_succ Z int_109 d (c.idx n)).symm

private theorem extended_tower_index_bound {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) :
    lift_index_map c.idx (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length =
      (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length := by
  rw [center_tower_length_successor, center_tower_length_successor, shift_index_succ, c.scheme_eq]

private theorem extended_tower_index_strict {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    lift_index_map c.idx j < (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length := by
  have hlen' := center_tower_length_successor (Z.comap φ) hZ' d'
  have hlen := center_tower_length_successor Z int_109 d
  rw [hlen'] at hj
  rw [hlen]
  cases j with
  | zero =>
      simp only [reindex_zero]
      omega
  | succ n =>
      have hn : n < d'.blowup_sequence_of_tower_with_centers.length := by omega
      have hc := c.scheme_bound n hn
      simp only [shift_index_succ]
      omega

private theorem extended_tower_reindex {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (h_arg_13124 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    lift_index_map c.idx j < lift_index_map c.idx (j + 1) := by
  cases j with
  | zero =>
      simp only [reindex_zero, shift_index_succ]
      omega
  | succ n =>
      have hn : n < d'.blowup_sequence_of_tower_with_centers.length := by
        rw [center_tower_length_successor] at hj
        omega
      have exists_square_parameter_configuration : c.idx n < c.idx (n + 1) := c.scheme_dimension_bound n hn
      simp only [shift_index_succ]
      omega

private theorem extend_tower_proj_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) (n : ℕ) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).proj (n + 1) = d.proj n := by
  induction n with
  | zero =>
      rw [SchemeTowerOver.proj_succ (SchemeTowerOver.extend_tower_map Z int_109 d) 0,
        SchemeTowerOver.extend_tower_map_zero Z int_109 d,
        SchemeTowerOver.proj_zero_1 (SchemeTowerOver.extend_tower_map Z int_109 d)]
      exact (Category.comp_id _).trans (SchemeTowerOver.proj_zero_1 d).symm
  | succ m ih =>
      rw [SchemeTowerOver.proj_succ (SchemeTowerOver.extend_tower_map Z int_109 d) (m + 1),
        SchemeTowerOver.extend_tower_map_succ Z int_109 d m, ih]
      exact (SchemeTowerOver.proj_succ d m).symm

private theorem tower_structure_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = 𝟙 Y :=
  (SchemeTowerOver.structure_morphism_eq_proj (SchemeTowerOver.extend_tower_map Z int_109 d) 0).trans
    ((SchemeTowerOver.proj_zero_1 (SchemeTowerOver.extend_tower_map Z int_109 d)).trans rfl)

private theorem extended_projection_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) (n : ℕ) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (n + 1) = d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec n :=
  (SchemeTowerOver.structure_morphism_eq_proj (SchemeTowerOver.extend_tower_map Z int_109 d) (n + 1)).trans
    ((extend_tower_proj_succ Z int_109 d n).trans (SchemeTowerOver.structure_morphism_eq_proj d n).symm)

private theorem eq_to_hom_comp_hom_comp_eq_to_hom {A B : Scheme.{u}} (f : A ⟶ B) (h1 : A = A)
    (h2 : B = B) : eqToHom h1 ≫ f ≫ eqToHom h2 = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem extended_tower_initial_index {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    tower_map_ideal_condition c Z int_109 hZ' 0 hj = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem extended_tower_successor_bound {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (n : ℕ)
    (h : n + 1 ≤ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length)
    (hn : n ≤ d'.blowup_sequence_of_tower_with_centers.length) :
    tower_map_ideal_condition c Z int_109 hZ' (n + 1) h = c.map n hn := by
  show eqToHom (extend_product_succ (Z.comap φ) hZ' d' n) ≫
      c.map n (le_length_of_succ_le_extended (Z.comap φ) hZ' d' n h) ≫
      eqToHom (extend_product_succ Z int_109 d (c.idx n)).symm = c.map n hn
  exact eq_to_hom_comp_hom_comp_eq_to_hom (c.map n hn) (extend_product_succ (Z.comap φ) hZ' d' n)
    (extend_product_succ Z int_109 d (c.idx n)).symm

private theorem extended_tower_map_zero {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    IsPullback (tower_map_ideal_condition c Z int_109 hZ' 0 hj)
      ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0)
      ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (lift_index_map c.idx 0)) φ := by
  have key : IsPullback φ (𝟙 X') (𝟙 X) φ := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  have h1 : tower_map_ideal_condition c Z int_109 hZ' 0 hj = φ := extended_tower_initial_index c Z int_109 hZ' hj
  have h2 : (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = 𝟙 X' :=
    tower_structure_zero (Z.comap φ) hZ' d'
  have h3 : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (lift_index_map c.idx 0) = 𝟙 X :=
    tower_structure_zero Z int_109 d
  rw [h1, h2, h3]
  exact key

private theorem extended_tower_map_succ {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (n : ℕ)
    (hj : n + 1 ≤ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    IsPullback (tower_map_ideal_condition c Z int_109 hZ' (n + 1) hj)
      ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (n + 1))
      ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (lift_index_map c.idx (n + 1))) φ := by
  have h1 : tower_map_ideal_condition c Z int_109 hZ' (n + 1) hj =
      c.map n (le_length_of_succ_le_extended (Z.comap φ) hZ' d' n hj) :=
    extended_tower_successor_bound c Z int_109 hZ' n hj (le_length_of_succ_le_extended (Z.comap φ) hZ' d' n hj)
  have h2 : (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (n + 1) =
      d'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec n := extended_projection_succ (Z.comap φ) hZ' d' n
  have h3 : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (lift_index_map c.idx (n + 1)) =
      d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (c.idx n) := extended_projection_succ Z int_109 d (c.idx n)
  rw [h1, h2, h3]
  exact c.isPullback n (le_length_of_succ_le_extended (Z.comap φ) hZ' d' n hj)

private theorem extended_tower_map_compatibility {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j ≤ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    IsPullback (tower_map_ideal_condition c Z int_109 hZ' j hj)
      ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j)
      ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (lift_index_map c.idx j)) φ := by
  cases j with
  | zero => exact extended_tower_map_zero c Z int_109 hZ' _
  | succ n => exact extended_tower_map_succ c Z int_109 hZ' n _

private theorem commutative_square_cast {A' B' A B Y' Y V' V : Scheme.{u}}
    (h_loc_5979 : A' = Y') (h_loc_19995 : B' = V') (e0 : A = Y) (e1 : B = V)
    {s' : V' ⟶ Y'} {ψ : Y' ⟶ Y} {m : V' ⟶ V} {s : V ⟶ Y}
    (hw : m ≫ s = s' ≫ ψ)
    {L1 : B' ⟶ A'} {L2 : A' ⟶ A} {maximal_valuation_difference : B' ⟶ B} {has_prescribed_valuation_weights_1 : B ⟶ A}
    (coefficient_norm_4 : HEq L1 s') (hL2 : HEq L2 ψ) (hR1 : HEq maximal_valuation_difference m) (h_le_389 : HEq has_prescribed_valuation_weights_1 s) :
    L1 ≫ L2 = maximal_valuation_difference ≫ has_prescribed_valuation_weights_1 := by
  subst h_loc_5979
  subst h_loc_19995
  subst e0
  subst e1
  have h1 : L1 = s' := eq_of_heq coefficient_norm_4
  have h2 : L2 = ψ := eq_of_heq hL2
  have h3 : maximal_valuation_difference = m := eq_of_heq hR1
  have h4 : has_prescribed_valuation_weights_1 = s := eq_of_heq h_le_389
  rw [h1, h2, h3, h4, hw]

private theorem extended_tower_transition_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) (n : ℕ) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.transition_map (n + 1) = d.blowup_sequence_of_tower_with_centers.transition_map n := by
  rw [SchemeTowerOver.tower_of_centers_transition_map, SchemeTowerOver.tower_of_centers_transition_map, SchemeTowerOver.extend_tower_map_succ]

private theorem extend_tower_transition_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.transition_map 0 = d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 := by
  rw [SchemeTowerOver.tower_of_centers_transition_map, SchemeTowerOver.extend_tower_map_zero, BlowupSequence_1.structure_morphism_zero,
    SchemeTowerOver.tower_of_centers_iso_zero]

private theorem extend_tower_structure_morphism {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) (m : ℕ) (h : 0 ≤ m) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h =
      (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec m := by
  rw [BlowupSequence_1.structure_morphism_eq_descend, SchemeTowerOver.tower_of_centers_iso_zero, SchemeTowerOver.extend_iso_zero_1,
    Iso.refl_hom]
  exact (Category.comp_id _).symm

private theorem tower_descent_proof_irrel {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) (n : ℕ) (h : n + 1 ≤ n + 1 + 1)
    (h' : n ≤ n + 1) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h = d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h' :=
  ((BlowupSequence_1.transition_map_eq_descend (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers (n + 1)).symm.trans
      (extended_tower_transition_succ Z int_109 d n)).trans
    (BlowupSequence_1.transition_map_eq_descend d.blowup_sequence_of_tower_with_centers n)

private theorem descend_relation_congr {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) {a b : ℕ} (hab : a ≤ b)
    (h : a + 1 ≤ b + 1) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h = d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem hab := by
  revert h
  induction b, hab using Nat.le_induction with
  | base =>
      intro h
      exact (BlowupSequence_1.tower_transition_self (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers h).trans
        (BlowupSequence_1.tower_transition_self d.blowup_sequence_of_tower_with_centers (le_refl a)).symm
  | succ m hm ih =>
      intro h
      have e1 : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.add_le_add_right hm 1) =
          d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem hm := ih (Nat.add_le_add_right hm 1)
      have e2 : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ (m + 1)) =
          d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ m) :=
        tower_descent_proof_irrel Z int_109 d m (Nat.le_succ (m + 1)) (Nat.le_succ m)
      have spe_100 : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem h =
          (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ (m + 1)) ≫
            (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (Nat.add_le_add_right hm 1) :=
        (BlowupSequence_1.transition_comp_1 (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers
          (Nat.add_le_add_right hm 1) (Nat.le_succ (m + 1))).symm
      rw [spe_100, e1, e2]
      exact BlowupSequence_1.transition_comp_1 d.blowup_sequence_of_tower_with_centers hm (Nat.le_succ m)

private theorem extended_tower_transition_compatibility {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.transition_map j ≫
        tower_map_ideal_condition c Z int_109 hZ' j (le_of_lt hj) =
      tower_map_ideal_condition c Z int_109 hZ' (j + 1) hj ≫
        (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem
          (le_of_lt (extended_tower_reindex c Z int_109 hZ' j hj)) := by
  cases j with
  | zero =>
      have hlen : 0 ≤ d'.blowup_sequence_of_tower_with_centers.length := Nat.zero_le _
      refine commutative_square_cast (extended_tower_zero (Z.comap φ) hZ' d')
        (extend_product_succ (Z.comap φ) hZ' d' 0)
        (extended_tower_zero Z int_109 d)
        (extend_product_succ Z int_109 d (c.idx 0))
        ((c.isPullback 0 hlen).w) ?_ ?_ ?_ ?_
      · exact heq_of_eq (extend_tower_transition_zero (Z.comap φ) hZ' d')
      · exact heq_of_eq (extended_tower_initial_index c Z int_109 hZ' (le_of_lt hj))
      · exact heq_of_eq (extended_tower_successor_bound c Z int_109 hZ' 0 hj hlen)
      · exact heq_of_eq ((extend_tower_structure_morphism Z int_109 d (c.idx 0 + 1) (Nat.zero_le _)).trans
          (extended_projection_succ Z int_109 d (c.idx 0)))
  | succ n =>
      have hn : n < d'.blowup_sequence_of_tower_with_centers.length := by
        have hlen := center_tower_length_successor (Z.comap φ) hZ' d'
        omega
      refine commutative_square_cast (extend_product_succ (Z.comap φ) hZ' d' n)
        (extend_product_succ (Z.comap φ) hZ' d' (n + 1))
        (extend_product_succ Z int_109 d (c.idx n))
        (extend_product_succ Z int_109 d (c.idx (n + 1)))
        ((c.step n hn).symm) ?_ ?_ ?_ ?_
      · exact heq_of_eq (extended_tower_transition_succ (Z.comap φ) hZ' d' n)
      · exact heq_of_eq (extended_tower_successor_bound c Z int_109 hZ' n (le_of_lt hj) (le_of_lt hn))
      · exact heq_of_eq (extended_tower_successor_bound c Z int_109 hZ' (n + 1) hj hn)
      · exact heq_of_eq (descend_relation_congr Z int_109 d (le_of_lt (c.scheme_dimension_bound n hn))
          (Nat.add_le_add_right (le_of_lt (c.scheme_dimension_bound n hn)) 1))

private theorem ideal_sheaf_comap_congr {A A' B B' : Scheme.{u}} (hA : A' = A) (hB : B = B')
    (g : A ⟶ B) (J : B.IdealSheafData) (K : A.IdealSheafData) (hK : K = J.comap g)
    (J' : A'.IdealSheafData) (SiegelAnalyticHypotheses : B'.IdealSheafData)
    (h_loc_13515 : HEq SiegelAnalyticHypotheses J) (hJ' : HEq J' K) :
    J' = SiegelAnalyticHypotheses.comap (eqToHom hA ≫ g ≫ eqToHom hB) := by
  subst hA
  subst hB
  have e1 : SiegelAnalyticHypotheses = J := eq_of_heq h_loc_13515
  have e2 : J' = K := eq_of_heq hJ'
  rw [e1, e2, hK]
  simp

private theorem extended_tower_center_compatibility {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.center j =
      ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center (lift_index_map c.idx j)).comap
        (tower_map_ideal_condition c Z int_109 hZ' j (le_of_lt hj)) := by
  cases j with
  | zero =>
      refine ideal_sheaf_comap_congr (extended_tower_zero (Z.comap φ) hZ' d')
        (extended_tower_zero Z int_109 d).symm φ Z (Z.comap φ) rfl
        ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.center 0)
        ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center 0) ?_ ?_
      · exact heq_of_eq ((SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map Z int_109 d) 0).trans
          (SchemeTowerOver.extend_center_zero Z int_109 d))
      · exact heq_of_eq
          ((SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d') 0).trans
            (SchemeTowerOver.extend_center_zero (Z.comap φ) hZ' d'))
  | succ n =>
      have hlen : (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length
          = d'.blowup_sequence_of_tower_with_centers.length + 1 := center_tower_length_successor (Z.comap φ) hZ' d'
      have hn' : n < d'.blowup_sequence_of_tower_with_centers.length := by omega
      refine ideal_sheaf_comap_congr (extend_product_succ (Z.comap φ) hZ' d' n)
        (extend_product_succ Z int_109 d (c.idx n)).symm (c.map n (le_of_lt hn'))
        (d.blowup_sequence_of_tower_with_centers.center (c.idx n)) (d'.blowup_sequence_of_tower_with_centers.center n) (c.comap_eq_center n hn')
        ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.center (n + 1))
        ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center (c.idx n + 1)) ?_ ?_
      · exact heq_of_eq
          ((SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map Z int_109 d) (c.idx n + 1)).trans
            ((SchemeTowerOver.extend_center_succ Z int_109 d (c.idx n)).trans
              (SchemeTowerOver.tower_center_eq d (c.idx n)).symm))
      · exact heq_of_eq
          ((SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d') (n + 1)).trans
            ((SchemeTowerOver.extend_center_succ (Z.comap φ) hZ' d' n).trans
              (SchemeTowerOver.tower_center_eq d' n).symm))

private theorem extended_tower_index_of_nontrivial_center {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (h_arg_13124 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (eva_108 : Z.comap φ ≠ ⊤) (j : ℕ)
    (hj : j < (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.center j ≠ ⊤ := by
  have hlen : (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length = d'.blowup_sequence_of_tower_with_centers.length + 1 :=
    center_tower_length_successor (Z.comap φ) hZ' d'
  cases j with
  | zero =>
      have h0 : (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.center 0 = Z.comap φ :=
        (SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d') 0).trans
          (SchemeTowerOver.extend_center_zero (Z.comap φ) hZ' d')
      intro htop
      exact eva_108 (h0.symm.trans htop)
  | succ n =>
      have hn : n < d'.blowup_sequence_of_tower_with_centers.length := by omega
      have h1 : (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.center (n + 1) =
          d'.blowup_sequence_of_tower_with_centers.center n :=
        (SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d') (n + 1)).trans
          ((SchemeTowerOver.extend_center_succ (Z.comap φ) hZ' d' n).trans
            (SchemeTowerOver.tower_center_eq d' n).symm)
      intro htop
      exact c.finite_type_scheme_reduction n hn (h1.symm.trans htop)

private theorem extend_tower_center_succ {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) (n : ℕ) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center (n + 1) = d.blowup_sequence_of_tower_with_centers.center n :=
  (SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map Z int_109 d) (n + 1)).trans
    ((SchemeTowerOver.extend_center_succ Z int_109 d n).trans (SchemeTowerOver.tower_center_eq d n).symm)

private theorem extend_tower_step_bound {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (i : ℕ)
    (hi : i < (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length)
    (h_loc_19713 : ∀ j : ℕ, j < (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length →
      lift_index_map c.idx j ≠ i)
    (z : ↥((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.extend_by_product i))
    (hz : z ∈ ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i).base z := by
  have hlen' : (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length = d'.blowup_sequence_of_tower_with_centers.length + 1 :=
    center_tower_length_successor (Z.comap φ) hZ' d'
  have hlen : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length = d.blowup_sequence_of_tower_with_centers.length + 1 :=
    center_tower_length_successor Z int_109 d
  have h0 : lift_index_map c.idx 0 ≠ i := h_loc_19713 0 (by omega)
  rw [reindex_zero] at h0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : n < d.blowup_sequence_of_tower_with_centers.length := by omega
  have h_loc_5269 : ∀ m : ℕ, m < d'.blowup_sequence_of_tower_with_centers.length → c.idx m ≠ n := by
    intro m hm hmn
    exact h_loc_19713 (m + 1) (by omega) (by rw [shift_index_succ, hmn])
  have bounded_integral_weighted_coeff : z ∈ (d.blowup_sequence_of_tower_with_centers.center n).support := by
    have hz2 := hz
    rw [extend_tower_center_succ Z int_109 d n] at hz2
    exact hz2
  intro heq
  refine c.omitted n hn h_loc_5269 z bounded_integral_weighted_coeff x' ?_
  rw [← extended_projection_succ Z int_109 d n]
  exact heq

def extend_tower_map {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (eva_108 : Z.comap φ ≠ ⊤) :
    ReindexedSchemeTowerMap φ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers
      (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers where
  idx := lift_index_map c.idx
  map := tower_map_ideal_condition c Z int_109 hZ'
  scheme_eq := extended_tower_index_bound c Z int_109 hZ'
  scheme_bound := extended_tower_index_strict c Z int_109 hZ'
  scheme_dimension_bound := extended_tower_reindex c Z int_109 hZ'
  isPullback := extended_tower_map_compatibility c Z int_109 hZ'
  step := extended_tower_transition_compatibility c Z int_109 hZ'
  comap_eq_center := extended_tower_center_compatibility c Z int_109 hZ'
  finite_type_scheme_reduction := extended_tower_index_of_nontrivial_center c Z int_109 hZ' eva_108
  omitted := extend_tower_step_bound c Z int_109 hZ'

private def extended_tower_morphism {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.blowup_sequence_of_tower_with_centers.length) :
    d'.blowup_sequence_of_tower_with_centers.extend_by_product j ⟶ (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.extend_by_product (reindex_sequence c.idx j) :=
  c.map j hj ≫ eqToHom (extend_product_succ Z int_109 d (c.idx j)).symm

private theorem extend_tower_length_bound {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) :
    reindex_sequence c.idx d'.blowup_sequence_of_tower_with_centers.length = (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length := by
  rw [reindex_sequence_apply, center_tower_length_successor, c.scheme_eq]

private theorem extended_index_lt_length {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (j : ℕ) (hj : j < d'.blowup_sequence_of_tower_with_centers.length) :
    reindex_sequence c.idx j < (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length := by
  have hlen : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length = d.blowup_sequence_of_tower_with_centers.length + 1 :=
    center_tower_length_successor Z int_109 d
  have hc : c.idx j < d.blowup_sequence_of_tower_with_centers.length := c.scheme_bound j hj
  rw [hlen, reindex_sequence_apply]
  omega

private theorem reindex_sequence_lt_succ {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (h_arg_13124 : ideal_morphism_condition (𝟙 X) Z) (j : ℕ) (hj : j < d'.blowup_sequence_of_tower_with_centers.length) :
    reindex_sequence c.idx j < reindex_sequence c.idx (j + 1) := by
  have h : c.idx j < c.idx (j + 1) := c.scheme_dimension_bound j hj
  simp only [reindex_sequence_apply]
  omega

private theorem is_pullback_reindexed_tower_step {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.blowup_sequence_of_tower_with_centers.length) :
    IsPullback (extended_tower_morphism c Z int_109 j hj) (d'.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec j)
      ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (reindex_sequence c.idx j)) φ := by
  have h1 : extended_tower_morphism c Z int_109 j hj = c.map j hj := by
    show c.map j hj ≫ 𝟙 (d.blowup_sequence_of_tower_with_centers.extend_by_product (c.idx j)) = c.map j hj
    simp
  have h2 : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (reindex_sequence c.idx j) =
      d.blowup_sequence_of_tower_with_centers.structure_morphism_to_spec (c.idx j) := extended_projection_succ Z int_109 d (c.idx j)
  rw [h1, h2]
  exact c.isPullback j hj

private theorem comp_eq_to_hom_self {A B : Scheme.{u}} (f : A ⟶ B) (h : B = B) :
    f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

private theorem extended_map_eq_original {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.blowup_sequence_of_tower_with_centers.length) :
    extended_tower_morphism c Z int_109 j hj = c.map j hj :=
  comp_eq_to_hom_self (c.map j hj) (extend_product_succ Z int_109 d (c.idx j)).symm

private theorem reindexed_tower_transition_commutes {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (j : ℕ) (hj : j < d'.blowup_sequence_of_tower_with_centers.length) :
    d'.blowup_sequence_of_tower_with_centers.transition_map j ≫ extended_tower_morphism c Z int_109 j (le_of_lt hj) =
      extended_tower_morphism c Z int_109 (j + 1) hj ≫
        (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem
          (le_of_lt (reindex_sequence_lt_succ c Z int_109 j hj)) := by
  have h1 : extended_tower_morphism c Z int_109 j (le_of_lt hj) = c.map j (le_of_lt hj) :=
    extended_map_eq_original c Z int_109 j (le_of_lt hj)
  have h2 : extended_tower_morphism c Z int_109 (j + 1) hj = c.map (j + 1) hj :=
    extended_map_eq_original c Z int_109 (j + 1) hj
  have h_loc_3218 : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem
        (le_of_lt (reindex_sequence_lt_succ c Z int_109 j hj)) =
      d.blowup_sequence_of_tower_with_centers.exists_prime_le_of_derivative_det_not_mem (le_of_lt (c.scheme_dimension_bound j hj)) :=
    descend_relation_congr Z int_109 d (le_of_lt (c.scheme_dimension_bound j hj))
      (le_of_lt (reindex_sequence_lt_succ c Z int_109 j hj))
  rw [h1, h2, h_loc_3218]
  exact c.step j hj

private theorem comap_eq_of_heq {A B B' : Scheme.{u}} (hB : B = B') (g : A ⟶ B)
    (J : B.IdealSheafData) (J' : B'.IdealSheafData) (K : A.IdealSheafData)
    (hK : K = J.comap g) (blo_104 : HEq J' J) :
    K = J'.comap (g ≫ eqToHom hB) := by
  subst hB
  have h1 : J' = J := eq_of_heq blo_104
  subst h1
  rw [hK]
  simp

private theorem reindexed_center_eq_comap {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (j : ℕ) (hj : j < d'.blowup_sequence_of_tower_with_centers.length) :
    d'.blowup_sequence_of_tower_with_centers.center j =
      ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center (reindex_sequence c.idx j)).comap
        (extended_tower_morphism c Z int_109 j (le_of_lt hj)) := by
  have hc : d'.blowup_sequence_of_tower_with_centers.center j =
      (d.blowup_sequence_of_tower_with_centers.center (c.idx j)).comap (c.map j (le_of_lt hj)) := c.comap_eq_center j hj
  have blo_104 : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center (c.idx j + 1) =
      d.blowup_sequence_of_tower_with_centers.center (c.idx j) :=
    (SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map Z int_109 d) (c.idx j + 1)).trans
      ((SchemeTowerOver.extend_center_succ Z int_109 d (c.idx j)).trans
        (SchemeTowerOver.tower_center_eq d (c.idx j)).symm)
  show d'.blowup_sequence_of_tower_with_centers.center j =
      ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center (c.idx j + 1)).comap
        (c.map j (le_of_lt hj) ≫ eqToHom (extend_product_succ Z int_109 d (c.idx j)).symm)
  exact comap_eq_of_heq (extend_product_succ Z int_109 d (c.idx j)).symm
    (c.map j (le_of_lt hj)) (d.blowup_sequence_of_tower_with_centers.center (c.idx j))
    ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center (c.idx j + 1))
    (d'.blowup_sequence_of_tower_with_centers.center j) hc (heq_of_eq blo_104)

private theorem reindexed_center_ne_top_1 {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (_Z : X.IdealSheafData)
    (h_arg_13124 : ideal_morphism_condition (𝟙 X) _Z) (j : ℕ) (hj : j < d'.blowup_sequence_of_tower_with_centers.length) :
    d'.blowup_sequence_of_tower_with_centers.center j ≠ ⊤ := c.finite_type_scheme_reduction j hj

private theorem reindexed_tower_length_bound {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (htop : Z.comap φ = ⊤) (i : ℕ)
    (hi : i < (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length)
    (h_loc_19713 : ∀ j : ℕ, j < d'.blowup_sequence_of_tower_with_centers.length → reindex_sequence c.idx j ≠ i)
    (z : ↥((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.extend_by_product i))
    (hz : z ∈ ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec i).base z := by
  have hlen : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.length = d.blowup_sequence_of_tower_with_centers.length + 1 :=
    center_tower_length_successor Z int_109 d
  cases i with
  | zero =>
      intro heq
      have hc0 : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center 0 = Z :=
        (SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map Z int_109 d) 0).trans
          (SchemeTowerOver.extend_center_zero Z int_109 d)
      have h_loc_568 : z ∈ Z.support := by
        rw [hc0] at hz
        exact hz
      have hst : (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.structure_morphism_to_spec 0 = 𝟙 X :=
        tower_structure_zero Z int_109 d
      have hb : φ.base x' ∈ Z.support := by
        rw [heq, hst]
        exact h_loc_568
      have hmem : x' ∈ (Z.comap φ).support :=
        AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr hb
      exact AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support
        (Z.comap φ) x' hmem htop
  | succ n =>
      have hn : n < d.blowup_sequence_of_tower_with_centers.length := by omega
      have h_loc_5269 : ∀ m : ℕ, m < d'.blowup_sequence_of_tower_with_centers.length → c.idx m ≠ n := by
        intro m hm hmn
        exact h_loc_19713 m hm (by rw [reindex_sequence_apply, hmn])
      have bounded_integral_weighted_coeff : z ∈ (d.blowup_sequence_of_tower_with_centers.center n).support := by
        have hz2 := hz
        rw [extend_tower_center_succ Z int_109 d n] at hz2
        exact hz2
      intro heq
      refine c.omitted n hn h_loc_5269 z bounded_integral_weighted_coeff x' ?_
      rw [← extended_projection_succ Z int_109 d n]
      exact heq

def extended_center_tower {φ : X' ⟶ X} {d' : SchemeTowerOver X'} {d : SchemeTowerOver X}
    (c : ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    ReindexedSchemeTowerMap φ d'.blowup_sequence_of_tower_with_centers (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers where
  idx := reindex_sequence c.idx
  map := extended_tower_morphism c Z int_109
  scheme_eq := extend_tower_length_bound c Z int_109
  scheme_bound := extended_index_lt_length c Z int_109
  scheme_dimension_bound := reindex_sequence_lt_succ c Z int_109
  isPullback := is_pullback_reindexed_tower_step c Z int_109
  step := reindexed_tower_transition_commutes c Z int_109
  comap_eq_center := reindexed_center_eq_comap c Z int_109
  finite_type_scheme_reduction := reindexed_center_ne_top_1 c Z int_109
  omitted := reindexed_tower_length_bound c Z int_109 htop

end ReindexedSchemeTowerMap

theorem compatible_blowup_sequences.extend_tower_map {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : SchemeTowerOver X'}
    {d : SchemeTowerOver X} (h : compatible_blowup_sequences φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) (eva_108 : Z.comap φ ≠ ⊤) :
    compatible_blowup_sequences φ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers
      (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers := by
  obtain ⟨c⟩ := h.nonempty_reindexed_tower_map
  exact (c.extend_tower_map Z int_109 hZ' eva_108).compatible_blowups_of_reindexed_map

theorem compatible_blowup_sequences.extended_center_tower {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : SchemeTowerOver X'}
    {d : SchemeTowerOver X} (h : compatible_blowup_sequences φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    compatible_blowup_sequences φ d'.blowup_sequence_of_tower_with_centers (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers := by
  obtain ⟨c⟩ := h.nonempty_reindexed_tower_map
  exact (c.extended_center_tower Z int_109 htop).compatible_blowups_of_reindexed_map

private def tower_comparison_map {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : SchemeTowerOver X'}
    {d : SchemeTowerOver X} (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z)
    (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.blowup_sequence_of_tower_with_centers.length → (d'.blowup_sequence_of_tower_with_centers.extend_by_product i ⟶ d.blowup_sequence_of_tower_with_centers.extend_by_product i)) :
    ∀ i : ℕ, i ≤ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length →
      ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.extend_by_product i ⟶
        (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.extend_by_product i)
  | 0, _ =>
      eqToHom (ReindexedSchemeTowerMap.extended_tower_zero (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (ReindexedSchemeTowerMap.extended_tower_zero Z int_109 d).symm
  | (n + 1), h =>
      eqToHom (ReindexedSchemeTowerMap.extend_product_succ (Z.comap φ) hZ' d' n) ≫
        σ n (ReindexedSchemeTowerMap.le_length_of_succ_le_extended (Z.comap φ) hZ' d' n h) ≫
        eqToHom (ReindexedSchemeTowerMap.extend_product_succ Z int_109 d n).symm

private theorem exists_reindexed_tower_maps {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : SchemeTowerOver X'}
    {d : SchemeTowerOver X} (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z)
    (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.blowup_sequence_of_tower_with_centers.length → (d'.blowup_sequence_of_tower_with_centers.extend_by_product i ⟶ d.blowup_sequence_of_tower_with_centers.extend_by_product i))
    (h : 0 ≤ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length) :
    tower_comparison_map φ Z int_109 hZ' σ 0 h = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem exists_tower_comparison_map {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : SchemeTowerOver X'}
    {d : SchemeTowerOver X} (Z : X.IdealSheafData) (int_109 : ideal_morphism_condition (𝟙 X) Z)
    (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.blowup_sequence_of_tower_with_centers.length → (d'.blowup_sequence_of_tower_with_centers.extend_by_product i ⟶ d.blowup_sequence_of_tower_with_centers.extend_by_product i)) (n : ℕ)
    (h : n + 1 ≤ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length)
    (hn : n ≤ d'.blowup_sequence_of_tower_with_centers.length) :
    tower_comparison_map φ Z int_109 hZ' σ (n + 1) h = σ n hn := by
  show 𝟙 (d'.blowup_sequence_of_tower_with_centers.extend_by_product n) ≫ σ n hn ≫ 𝟙 (d.blowup_sequence_of_tower_with_centers.extend_by_product n) = σ n hn
  simp

private theorem extended_tower_iso_zero_hom {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.isoZero.hom = 𝟙 Y := by
  rw [SchemeTowerOver.tower_of_centers_iso_zero, SchemeTowerOver.extend_iso_zero_1, Iso.refl_hom]

private theorem transport_projection_commutes {A B P Q : Scheme.{u}} (component_mul_projection_apply : P = A) (complex_auxiliary_function_1 : Q = B)
    (ψ : A ⟶ B) (I : Q ⟶ B) (J : P ⟶ A) (hI : HEq I (𝟙 B)) (blo_104 : HEq J (𝟙 A)) :
    (eqToHom component_mul_projection_apply ≫ ψ ≫ eqToHom complex_auxiliary_function_1.symm) ≫ I = J ≫ ψ := by
  subst component_mul_projection_apply
  subst complex_auxiliary_function_1
  have h1 := eq_of_heq hI
  have h2 := eq_of_heq blo_104
  rw [h1, h2]
  simp

private theorem extended_tower_transition_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.transition_map 0 = d.blowup_sequence_of_tower_with_centers.isoZero.hom := by
  rw [SchemeTowerOver.tower_of_centers_transition_map, SchemeTowerOver.extend_tower_map_zero, SchemeTowerOver.tower_of_centers_iso_zero]

private theorem extend_center_zero {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 Y) Z) (d : SchemeTowerOver Y) :
    (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center 0 = Z :=
  (SchemeTowerOver.tower_center_eq (SchemeTowerOver.extend_tower_map Z int_109 d) 0).trans
    (SchemeTowerOver.extend_center_zero Z int_109 d)

private theorem is_pullback_congr {P Q R S : Scheme.{u}} {f f' : P ⟶ Q} {g g' : P ⟶ R}
    {h h' : Q ⟶ S} {k k' : R ⟶ S} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f' g' h' k') : IsPullback f g h k := by
  rw [hf, hg, hh, hk]
  exact H

theorem scheme_data_compatible.extend_tower_map {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : SchemeTowerOver X'}
    {d : SchemeTowerOver X} (h : scheme_data_compatible φ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) (Z : X.IdealSheafData)
    (int_109 : ideal_morphism_condition (𝟙 X) Z) (hZ' : ideal_morphism_condition (𝟙 X') (Z.comap φ)) :
    scheme_data_compatible φ (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers
      (SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers := by
  obtain ⟨hlen, σ, h0, hpb, center_eq_comap_1⟩ := h
  refine ⟨?_, tower_comparison_map φ Z int_109 hZ' σ, ?_, ?_, ?_⟩
  · rw [ReindexedSchemeTowerMap.center_tower_length_successor (Z.comap φ) hZ' d',
      ReindexedSchemeTowerMap.center_tower_length_successor Z int_109 d, hlen]
  · exact transport_projection_commutes
      (ReindexedSchemeTowerMap.extended_tower_zero (Z.comap φ) hZ' d')
      (ReindexedSchemeTowerMap.extended_tower_zero Z int_109 d) φ
      ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.isoZero.hom)
      ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.isoZero.hom)
      (heq_of_eq (extended_tower_iso_zero_hom Z int_109 d))
      (heq_of_eq (extended_tower_iso_zero_hom (Z.comap φ) hZ' d'))
  · intro i hi
    cases i with
    | zero =>
        have hz : (0 : ℕ) ≤ d'.blowup_sequence_of_tower_with_centers.length := Nat.zero_le _
        have hsq : IsPullback (σ 0 hz) d'.blowup_sequence_of_tower_with_centers.isoZero.hom d.blowup_sequence_of_tower_with_centers.isoZero.hom φ :=
          (IsPullback.of_horiz_isIso ⟨h0.symm⟩).flip
        exact is_pullback_congr (exists_tower_comparison_map φ Z int_109 hZ' σ 0 hi hz)
          (extended_tower_transition_zero (Z.comap φ) hZ' d') (extended_tower_transition_zero Z int_109 d)
          (exists_reindexed_tower_maps φ Z int_109 hZ' σ hi.le) hsq
    | succ n =>
        have hlen' : (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length
            = d'.blowup_sequence_of_tower_with_centers.length + 1 := ReindexedSchemeTowerMap.center_tower_length_successor (Z.comap φ) hZ' d'
        have hn : n < d'.blowup_sequence_of_tower_with_centers.length := by omega
        exact is_pullback_congr (exists_tower_comparison_map φ Z int_109 hZ' σ (n + 1) hi hn)
          (ReindexedSchemeTowerMap.extended_tower_transition_succ (Z.comap φ) hZ' d' n)
          (ReindexedSchemeTowerMap.extended_tower_transition_succ Z int_109 d n)
          (exists_tower_comparison_map φ Z int_109 hZ' σ n hi.le hn.le) (hpb n hn)
  · intro i hi
    cases i with
    | zero =>
        exact ReindexedSchemeTowerMap.ideal_sheaf_comap_congr
          (ReindexedSchemeTowerMap.extended_tower_zero (Z.comap φ) hZ' d')
          (ReindexedSchemeTowerMap.extended_tower_zero Z int_109 d).symm φ Z (Z.comap φ) rfl
          ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.center 0)
          ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center 0)
          (heq_of_eq (extend_center_zero Z int_109 d))
          (heq_of_eq (extend_center_zero (Z.comap φ) hZ' d'))
    | succ n =>
        have hlen' : (SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.length
            = d'.blowup_sequence_of_tower_with_centers.length + 1 := ReindexedSchemeTowerMap.center_tower_length_successor (Z.comap φ) hZ' d'
        have hn : n < d'.blowup_sequence_of_tower_with_centers.length := by omega
        exact ReindexedSchemeTowerMap.ideal_sheaf_comap_congr
          (ReindexedSchemeTowerMap.extend_product_succ (Z.comap φ) hZ' d' n)
          (ReindexedSchemeTowerMap.extend_product_succ Z int_109 d n).symm (σ n hn.le)
          (d.blowup_sequence_of_tower_with_centers.center n) (d'.blowup_sequence_of_tower_with_centers.center n) (center_eq_comap_1 n hn)
          ((SchemeTowerOver.extend_tower_map (Z.comap φ) hZ' d').blowup_sequence_of_tower_with_centers.center (n + 1))
          ((SchemeTowerOver.extend_tower_map Z int_109 d).blowup_sequence_of_tower_with_centers.center (n + 1))
          (heq_of_eq (ReindexedSchemeTowerMap.extend_tower_center_succ Z int_109 d n))
          (heq_of_eq (ReindexedSchemeTowerMap.extend_tower_center_succ (Z.comap φ) hZ' d' n))

end SchemeGeometry_7

end
