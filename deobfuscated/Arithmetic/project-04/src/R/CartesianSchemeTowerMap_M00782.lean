import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.LaurentCoefficientBound_M09965
import R.TransformPullbackCompatibility_M83154
import R.TenVariableDegreeInduction_M28136
import R.MemSupportComapOfMemSupport_M17658
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure CartesianSchemeTowerMap {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSequence_1 X') (s : BlowupSequence_1 X) where
  comp : ∀ i : ℕ, i ≤ t.length → (t.extend_by_product i ⟶ s.extend_by_product i)
  comp_zero : comp 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g
  pullback : ∀ i : ℕ, ∀ hi : i < t.length,
    IsPullback (comp (i + 1) hi) (t.transition_map i) (s.transition_map i) (comp i hi.le)
  length_eq : t.length = s.length
  center_eq : ∀ i : ℕ, ∀ hi : i < t.length,
    t.center i = (s.center i).comap (comp i hi.le)

namespace CartesianSchemeTowerMap

variable {X' X : Scheme.{u}} {g : X' ⟶ X} {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}

theorem blowup_sequence_pullback_compatibility (D : CartesianSchemeTowerMap g t s) : scheme_data_compatible g t s :=
  ⟨D.length_eq, D.comp, D.comp_zero, D.pullback, D.center_eq⟩

theorem cartesian_tower_comp_zero (D : CartesianSchemeTowerMap g t s) :
    D.comp 0 (Nat.zero_le _) = t.isoZero.hom ≫ g ≫ s.isoZero.inv := by
  rw [← Category.assoc, ← D.comp_zero, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem flat_snd_of_pullback {W₁ W₂ W₃ h_arg_13741 : Scheme.{u}}
    {fst : W₁ ⟶ W₂} {snd : W₁ ⟶ W₃} {f : W₂ ⟶ h_arg_13741} {gg : W₃ ⟶ h_arg_13741}
    (sq : IsPullback fst snd f gg) (hf : AlgebraicGeometry.Flat f) :
    AlgebraicGeometry.Flat snd :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq hf

theorem flat_tower_component [AlgebraicGeometry.Flat g] (D : CartesianSchemeTowerMap g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have sq : IsPullback t.isoZero.hom (D.comp 0 hi) g s.isoZero.hom :=
        IsPullback.of_horiz_isIso ⟨D.comp_zero.symm⟩
      exact flat_snd_of_pullback sq inferInstance
  | succ j ih =>
      intro hi
      have hjl : j < t.length := hi
      exact flat_snd_of_pullback (D.pullback j hjl).flip (ih hjl.le)

theorem surjective_tower_component [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    (D : CartesianSchemeTowerMap g t s) (i : ℕ) (hi : i ≤ t.length) :
    AlgebraicGeometry.Surjective (D.comp i hi) :=
  (tower_map_of_compatible_components g t s t.length D.comp D.comp_zero D.pullback i hi).2

end CartesianSchemeTowerMap

noncomputable def scheme_data_compatible.tower_map_condition {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X} (h : scheme_data_compatible g t s) :
    CartesianSchemeTowerMap g t s where
  comp := h.2.choose
  comp_zero := h.2.choose_spec.1
  pullback := h.2.choose_spec.2.1
  length_eq := h.compatible_center_support
  center_eq := h.2.choose_spec.2.2

theorem IdealSheafTowerWithProjections.le_boundary_tower_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : IdealSheafTowerWithProjections p I m E) {i : ℕ} (hi : i ≤ t.length) :
    i ≤ t.boundary_tower_of_maximal.toBlowupSequence_1.length := by
  rw [IdealSheafTowerWithProjections.maximal_boundary_tower, SchemeTowerOver.scheme_tower_of_centers_length]
  exact hi

theorem IdealSheafTowerWithProjections.lt_boundary_tower_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : IdealSheafTowerWithProjections p I m E) {i : ℕ} (hi : i < t.length) :
    i < t.boundary_tower_of_maximal.toBlowupSequence_1.length := by
  rw [IdealSheafTowerWithProjections.maximal_boundary_tower, SchemeTowerOver.scheme_tower_of_centers_length]
  exact hi

section Data

variable {k : Type u} [Field k] {X' X : Scheme.{u}} {q : X' ⟶ Spec (CommRingCat.of k)}
  {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : SchemeTowerOver X}

def IdealSheafTowerWithProjections.tower_component_map
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ d.obj i :=
  D.comp i (t.le_boundary_tower_length hi)

theorem IdealSheafTowerWithProjections.tower_component_map_eq
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i ≤ t.length) :
    t.tower_component_map D i hi = D.comp i (t.le_boundary_tower_length hi) := rfl

theorem IdealSheafTowerWithProjections.tower_component_zero
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers) :
    t.tower_component_map D 0 (Nat.zero_le _) ≫ d.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

theorem IdealSheafTowerWithProjections.flat_tower_component_1 [AlgebraicGeometry.Flat g]
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (t.tower_component_map D i hi) := by
  rw [IdealSheafTowerWithProjections.tower_component_map_eq]
  exact D.flat_tower_component i (t.le_boundary_tower_length hi)

theorem IdealSheafTowerWithProjections.surjective_stage_of_tower [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Surjective (t.tower_component_map D i hi) := by
  rw [IdealSheafTowerWithProjections.tower_component_map_eq]
  exact D.surjective_tower_component i (t.le_boundary_tower_length hi)

theorem IdealSheafTowerWithProjections.cartesian_tower_length_eq
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers) :
    t.length = d.length := by
  have h := D.length_eq
  rw [IdealSheafTowerWithProjections.maximal_boundary_tower] at h
  simpa only [SchemeTowerOver.scheme_tower_of_centers_length] using h

theorem IdealSheafTowerWithProjections.tower_component_pullback
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i < t.length) :
    IsPullback (t.tower_component_map D (i + 1) (show i + 1 ≤ t.length from hi)) (t.map i) (d.map i)
      (t.tower_component_map D i hi.le) := by
  have h := D.pullback i (t.lt_boundary_tower_length hi)
  rw [IdealSheafTowerWithProjections.boundary_tower_transition_eq, SchemeTowerOver.tower_of_centers_transition_map] at h
  exact h

theorem IdealSheafTowerWithProjections.tower_component_succ
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i < t.length) :
    t.tower_component_map D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.tower_component_map D i hi.le :=
  (t.tower_component_pullback D i hi).w

theorem IdealSheafTowerWithProjections.cartesian_center_eq_comap
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i < t.length) :
    t.center i = (d.center i).comap (t.tower_component_map D i hi.le) :=
  D.center_eq i (t.lt_boundary_tower_length hi)

theorem IdealSheafTowerWithProjections.pullback_center_eq
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i < t.length) :
    pullback_ideal_sheaf (t.map i) (t.center i) =
      (pullback_ideal_sheaf (d.map i) (d.center i)).comap
        (t.tower_component_map D (i + 1) (show i + 1 ≤ t.length from hi)) := by
  have hc : t.center i = (d.center i).comap (t.tower_component_map D i hi.le) := t.cartesian_center_eq_comap D i hi
  have hsq : t.tower_component_map D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.tower_component_map D i hi.le := t.tower_component_succ D i hi
  rw [ideal_sheaf_pullback_eq_comap, ideal_sheaf_pullback_eq_comap, hc, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem IdealSheafTowerWithProjections.exists_transform_factor
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (height_ratio_le : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
      pullback_ideal_sheaf (d.map i) (d.center i) ^ m * B =
        (d.ideal_transform_tower I m i).comap (d.map i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i = (d.ideal_transform_tower I m i).comap (t.tower_component_map D i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.tower_component_map D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.tower_component_zero D
      rw [t.eq_zero_of_pderiv_closed, d.ideal_transform_tower_zero I m, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, h0]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h_loc_2026 : j < d.length := by
        have hlen := t.cartesian_tower_length_eq D
        omega
      have hct : pullback_ideal_sheaf (d.map j) (d.center j) ^ m * d.ideal_transform_tower I m (j + 1) =
          (d.ideal_transform_tower I m j).comap (d.map j) :=
        d.ideal_transform_comparison I m j (height_ratio_le j h_loc_2026)
      have h_loc_16384 : pullback_ideal_sheaf (t.map j) (t.center j) =
          (pullback_ideal_sheaf (d.map j) (d.center j)).comap (t.tower_component_map D (j + 1) hi) :=
        t.pullback_center_eq D j hj
      have hcomp : t.tower_component_map D (j + 1) hi ≫ d.map j = t.map j ≫ t.tower_component_map D j hj.le :=
        t.tower_component_succ D j hj
      have h_loc_17198 : t.ideal j = (d.ideal_transform_tower I m j).comap (t.tower_component_map D j hj.le) := ih hj.le
      have hsucc : pullback_ideal_sheaf (t.map j) (t.center j) ^ m * t.ideal (j + 1) =
          (t.ideal j).comap (t.map j) := t.boundary_index_lt_1 j hj
      have main : pullback_ideal_sheaf (t.map j) (t.center j) ^ m *
          (d.ideal_transform_tower I m (j + 1)).comap (t.tower_component_map D (j + 1) hi) =
          pullback_ideal_sheaf (t.map j) (t.center j) ^ m * t.ideal (j + 1) := by
        rw [hsucc, h_loc_17198, h_loc_16384, ← Scheme.IdealSheafData.comap_pow,
          ← Scheme.IdealSheafData.ideal_sheaf_comap_mul, hct, ← Scheme.IdealSheafData.comap_comp,
          ← Scheme.IdealSheafData.comap_comp, hcomp]
      exact (((pullback_ideal_sheaf_condition
        (t.boundary_lt_eq j hj)).pow m).laurent_coefficient_bound main).symm

theorem IdealSheafTowerWithProjections.flat_tower_transform_compatibility [AlgebraicGeometry.Flat g]
    (t : IdealSheafTowerWithProjections q (I.comap g) m (E.map fun A => A.comap g))
    (D : CartesianSchemeTowerMap g t.boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (h_loc_1758 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (h_loc_18819 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.boundary i = (d.transform_ideal_list_2 E i).map (fun A => A.comap (t.tower_component_map D i hi)) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.tower_component_map D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.tower_component_zero D
      have key : ∀ A : X.IdealSheafData,
          (A.comap g).comap t.isoZero.hom =
            (A.comap d.isoZero.hom).comap (t.tower_component_map D 0 hi) := by
        intro A
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h0]
      rw [IdealSheafTowerWithProjections.boundary_zero, SchemeTowerOver.transform_list_zero]
      simp only [List.map_map, Function.comp_def, key]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hlen : t.length = d.length := t.cartesian_tower_length_eq D
      have h_loc_2026 : j < d.length := by omega
      have : IsLocallyNoetherian (d.obj (j + 1)) := h_loc_1758 (j + 1) h_loc_2026
      have : IsLocallyNoetherian (t.obj (j + 1)) := h_loc_18819 (j + 1) hi
      have : AlgebraicGeometry.Flat (t.tower_component_map D j hj.le) := t.flat_tower_component_1 D j hj.le
      have hst : ∀ A : (d.obj j).IdealSheafData,
          transform_ideal_sheaf (t.map j) (t.center j) (A.comap (t.tower_component_map D j hj.le)) =
            (transform_ideal_sheaf (d.map j) (d.center j) A).comap (t.tower_component_map D (j + 1) hi) := by
        intro A
        have h := transform_pullback_compatibility (d.map j)
          (t.tower_component_map D j hj.le) (t.map j) (t.tower_component_map D (j + 1) hi)
          (t.tower_component_pullback D j hj) (d.center j) A (d.boundary_lt_eq j h_loc_2026)
        rw [h, t.cartesian_center_eq_comap D j hj]
      have h_loc_16384 : pullback_ideal_sheaf (t.map j) (t.center j) =
          (pullback_ideal_sheaf (d.map j) (d.center j)).comap (t.tower_component_map D (j + 1) hi) :=
        t.pullback_center_eq D j hj
      rw [t.local_index_lt j hj, ih hj.le, d.boundary_succ E j]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
        Function.comp_def, hst, h_loc_16384]

end Data

end SchemeGeometry_7

end
