import Mathlib
import R.LiftUnique_M92452
import R.CompBaseApply_M09175
import R.IdealSheafImageEqKernel_M61719
import R.AffineModelClosedImmersion_M12063
import R.IndexedLocusEqIsoImage_M08249
import R.CompatibleBlowupStep_M64734
import R.HomCongruenceOfTraceNondegenerate_M20159
import R.TransitionSuccEqComp_M05136
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.FiniteBlowupSequenceOfRelation_M95276

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace AffineModelClosedImmersion

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType self_adjoint_lie_projection_reindex]
  {S S' : AffineSchemeModel k Y self_adjoint_lie_projection_reindex}

theorem stage_bound_mono (P : AffineModelClosedImmersion S S') {i : ℕ} (hi : i ≤ S.sum_nat_abs_coeff_le) : i ≤ S'.sum_nat_abs_coeff_le := by
  rw [← P.coeff_nat_abs_sum_eq_of_support_subset]; exact hi

theorem stage_lt_of_immersion (P : AffineModelClosedImmersion S S') {i : ℕ} (hi : i < S.sum_nat_abs_coeff_le) : i < S'.sum_nat_abs_coeff_le := by
  rw [← P.coeff_nat_abs_sum_eq_of_support_subset]; exact hi

private def stage_iso_of_closed_immersion (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] :
    ∀ i : ℕ, i ≤ S'.sum_nat_abs_coeff_le → (S.stage_scheme i ≅ S'.stage_scheme i) := fun i =>
  Nat.rec (motive := fun n => n ≤ S'.sum_nat_abs_coeff_le → (S.stage_scheme n ≅ S'.stage_scheme n))
    (fun _ => eqToIso (S.stage_zero_eq_initial.trans S'.stage_zero_eq_initial.symm))
    (fun n ih hn => coprod.mapIso (ih (Nat.le_of_succ_le hn))
      (P.intermediate_stage_iso n (lt_of_lt_of_le (Nat.lt_succ_self n) hn))) i

theorem exists_compatible_stage_iso (P : AffineModelClosedImmersion S S')
    [AlgebraicGeometry.IsReduced Y] :
    ∃ e : ∀ i : ℕ, i ≤ S'.sum_nat_abs_coeff_le → (S.stage_scheme i ≅ S'.stage_scheme i),
      (∀ h : (0 : ℕ) ≤ S'.sum_nat_abs_coeff_le,
          (e 0 h).hom = eqToHom (S.stage_zero_eq_initial.trans S'.stage_zero_eq_initial.symm)) ∧
      (∀ (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le),
          S.successor_morphism i ≫ (e (i + 1) hi).hom = (e i hi.le).hom ≫ S'.successor_morphism i) ∧
      (∀ (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le),
          S.next_stage_morphism i ≫ (e (i + 1) hi).hom =
            (P.intermediate_stage_iso i hi).hom ≫ S'.next_stage_morphism i) := by
  refine ⟨stage_iso_of_closed_immersion P, fun _ => rfl, ?_, ?_⟩
  · intro i hi
    show (coprod.inl : S.stage_scheme i ⟶ S.stage_scheme i ⨿ S.stage_scheme_1 i) ≫
        coprod.map (stage_iso_of_closed_immersion P i hi.le).hom (P.intermediate_stage_iso i hi).hom =
      (stage_iso_of_closed_immersion P i hi.le).hom ≫
        (coprod.inl : S'.stage_scheme i ⟶ S'.stage_scheme i ⨿ S'.stage_scheme_1 i)
    simp
  · intro i hi
    show (coprod.inr : S.stage_scheme_1 i ⟶ S.stage_scheme i ⨿ S.stage_scheme_1 i) ≫
        coprod.map (stage_iso_of_closed_immersion P i hi.le).hom (P.intermediate_stage_iso i hi).hom =
      (P.intermediate_stage_iso i hi).hom ≫
        (coprod.inr : S'.stage_scheme_1 i ⟶ S'.stage_scheme i ⨿ S'.stage_scheme_1 i)
    simp

def tower_stage_iso (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.sum_nat_abs_coeff_le) : S.stage_scheme i ≅ S'.stage_scheme i :=
  P.exists_compatible_stage_iso.choose i hi

theorem comparison_zero_hom (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y]
    (h : (0 : ℕ) ≤ S'.sum_nat_abs_coeff_le) :
    (P.tower_stage_iso 0 h).hom =
      eqToHom (S.stage_zero_eq_initial.trans S'.stage_zero_eq_initial.symm) :=
  P.exists_compatible_stage_iso.choose_spec.1 h

@[reassoc]
theorem comparison_successor_naturality (P : AffineModelClosedImmersion S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    S.successor_morphism i ≫ (P.tower_stage_iso (i + 1) hi).hom =
      (P.tower_stage_iso i hi.le).hom ≫ S'.successor_morphism i :=
  P.exists_compatible_stage_iso.choose_spec.2.1 i hi

@[reassoc]
theorem comparison_aux_naturality (P : AffineModelClosedImmersion S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    S.next_stage_morphism i ≫ (P.tower_stage_iso (i + 1) hi).hom =
      (P.intermediate_stage_iso i hi).hom ≫ S'.next_stage_morphism i :=
  P.exists_compatible_stage_iso.choose_spec.2.2 i hi

def stage_scheme_iso (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.sum_nat_abs_coeff_le) : S.stage_scheme_2 i ≅ S'.stage_scheme_2 i :=
  coprod.mapIso (P.indexed_scheme_iso i hi) (P.tower_stage_iso i hi)

theorem stage_iso_hom_eq_coprod_map (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.sum_nat_abs_coeff_le) :
    (P.stage_scheme_iso i hi).hom =
      coprod.map (P.indexed_scheme_iso i hi).hom (P.tower_stage_iso i hi).hom := rfl

@[reassoc]
theorem stage_iso_inl (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.sum_nat_abs_coeff_le) :
    (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i) ≫ (P.stage_scheme_iso i hi).hom =
      (P.indexed_scheme_iso i hi).hom ≫ (coprod.inl : S'.indexed_scheme i ⟶ S'.stage_scheme_2 i) := by
  rw [P.stage_iso_hom_eq_coprod_map i hi]
  simp

@[reassoc]
theorem stage_iso_comp_inr (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.sum_nat_abs_coeff_le) :
    (coprod.inr : S.stage_scheme i ⟶ S.stage_scheme_2 i) ≫ (P.stage_scheme_iso i hi).hom =
      (P.tower_stage_iso i hi).hom ≫ (coprod.inr : S'.stage_scheme i ⟶ S'.stage_scheme_2 i) := by
  rw [P.stage_iso_hom_eq_coprod_map i hi]
  simp

private theorem comap_hom_inv {A B : Scheme.{u}} (e : A ≅ B) (I : B.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem comap_iso_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).comap e.hom = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]

private theorem comap_map_iso_square {A B A' B' : Scheme.{u}} (eA : A ≅ A') (eB : B ≅ B')
    (u : A ⟶ B) (u' : A' ⟶ B') (hcomm : u ≫ eB.hom = eA.hom ≫ u')
    (J : A'.IdealSheafData) :
    (J.map u').comap eB.hom = (J.comap eA.hom).map u := by
  have hcomm' : u' ≫ eB.inv = eA.inv ≫ u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hcomm, Category.assoc, eB.hom_inv_id,
      Category.comp_id]
  refine le_antisymm ?_ ?_
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _
      (Scheme.IdealSheafData.le_map_iff_comap_le.mp le_rfl)
  · have key : ((J.comap eA.hom).map u).comap eB.inv ≤ J.map u' := by
      rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm',
        Scheme.IdealSheafData.comap_comp]
      have h2 : (((J.comap eA.hom).map u).comap u).comap eA.inv ≤
          (J.comap eA.hom).comap eA.inv :=
        Scheme.IdealSheafData.comap_mono eA.inv
          (Scheme.IdealSheafData.le_map_iff_comap_le.mp
            (le_rfl : (J.comap eA.hom).map u ≤ (J.comap eA.hom).map u))
      rw [comap_hom_inv eA J] at h2
      exact h2
    have h3 : (((J.comap eA.hom).map u).comap eB.inv).comap eB.hom ≤
        (J.map u').comap eB.hom :=
      Scheme.IdealSheafData.comap_mono eB.hom key
    rwa [comap_iso_inv_hom eB] at h3

theorem stage_ideal_comap (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.sum_nat_abs_coeff_le) :
    (S'.stage_ideal_sheaf_1 i).comap (P.stage_scheme_iso i hi.le).hom = S.stage_ideal_sheaf_1 i := by
  have h := comap_map_iso_square (P.indexed_scheme_iso i hi.le) (P.stage_scheme_iso i hi.le)
      (coprod.inl : S.indexed_scheme i ⟶ S.stage_scheme_2 i)
      (coprod.inl : S'.indexed_scheme i ⟶ S'.stage_scheme_2 i)
      (P.stage_iso_inl i hi.le) (S'.stage_ideal_2 i)
  rw [P.comap_stage_ideal i hi] at h
  exact h

private theorem stage_transition_iso (P : AffineModelClosedImmersion S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.sum_nat_abs_coeff_le) :
    (P.stage_scheme_iso (i + 1) hi).hom ≫ S'.uniform_bound_of_monic_family i
      = S.uniform_bound_of_monic_family i ≫ (P.stage_scheme_iso i hi.le).hom := by
  refine coprod.hom_ext ?_ ?_
  · rw [P.stage_iso_inl_assoc (i + 1) hi, S'.coprod_inl_transition i, S.stage_transition_inl_comp i,
      P.stage_iso_inl i hi.le]
    exact P.stage_iso_transition_assoc i hi _
  · refine S.hom_ext_of_components i ?_ ?_
    · rw [P.stage_iso_comp_inr_assoc (i + 1) hi, P.comparison_successor_naturality_assoc i hi,
        S'.inr_comp_stage_transition i, S.transition_comp_eq_inr i,
        P.stage_iso_comp_inr i hi.le]
    · rw [P.stage_iso_comp_inr_assoc (i + 1) hi, P.comparison_aux_naturality_assoc i hi,
        S'.stage_transition_on_structure_map i, S.stage_inl_comp_eq i,
        P.stage_iso_inl i hi.le]
      exact P.stage_structure_map_naturality_assoc i hi _

theorem blowup_sequence_compatible_3 (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition) :
    (S.blowup_sequence h).isomorphic_blowup_sequences (S'.blowup_sequence h') := by
  refine ⟨P.coeff_nat_abs_sum_eq_of_support_subset, fun i hi => P.stage_scheme_iso i (P.stage_bound_mono hi), ?_, ?_, ?_⟩
  · show (P.stage_scheme_iso 0 (Nat.zero_le _)).hom ≫ S'.initial_scheme_iso.hom = S.initial_scheme_iso.hom
    refine coprod.hom_ext ?_ ?_
    · rw [P.stage_iso_inl_assoc 0 (Nat.zero_le _), S'.initial_iso_hom_eq,
        S.initial_iso_hom_eq]
      exact P.stage_iso_zero_commutes
    · have hB : IsInitial (S.stage_scheme 0) := initialIsInitial
      exact hB.hom_ext _ _
  · intro i hi
    rw [blowup_sequence_transition S' h' i, blowup_sequence_transition S h i]
    exact P.stage_transition_iso i (P.stage_lt_of_immersion hi)
  · intro i hi
    exact P.stage_ideal_comap i (P.stage_lt_of_immersion hi)

theorem induced_blowup_sequence_compatible (P : AffineModelClosedImmersion S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.ideal_sheaf_resolution_condition) (h' : S'.ideal_sheaf_resolution_condition) :
    (S.blowup_sequence_of_resolution h).isomorphic_blowup_sequences (S'.blowup_sequence_of_resolution h') :=
  (P.blowup_sequence_compatible_3 h h').compatible_blowup_step

end AffineModelClosedImmersion

end SchemeGeometry_7

end
