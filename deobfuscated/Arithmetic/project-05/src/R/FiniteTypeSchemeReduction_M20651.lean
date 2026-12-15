import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.SchemeHypothesis_M88821
import R.PropertyOfPullback_M40490
import R.FlatBaseChangeCompatible_M04576
import R.TenVariableDegreeInduction_M28136
import R.CompatibleBlowupStep_M84508
import R.CompatibleBlowupStep_M64734
import R.FiniteBlowupSequenceOfRelation_M78985
import R.PlaneInterpolationBound_M40628
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem not_mem_support_comap_top {A C : Scheme.{u}} (h : A ⟶ C) (x : ↥A) :
    x ∉ ((⊤ : C.IdealSheafData).comap h).support := by
  rw [Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.support_top]
  intro hx
  have hx' : x ∈ ((⊥ : TopologicalSpace.Closeds ↥A) : Set ↥A) := hx
  simp at hx'

theorem center_ne_top_of_compatible_1 {X : Scheme.{u}} (s : BlowupSequence_1 X)
    (h : compatible_blowup_sequences (𝟙 X) s s) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨r, _e, _hlt, hmono, htop, hsupp, -⟩ := h
  have h_loc_9869 : ∀ i : ℕ, i ≤ s.length → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 : r n < r (n + 1) := hmono n (n + 1) hn (Nat.lt_succ_self n)
      have h2 : n ≤ r n := ih (Nat.le_of_succ_le hn)
      omega
  have h_loc_8762 : ∀ d i : ℕ, i + d = s.length → r i + d ≤ s.length := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hii : i = s.length := by omega
      subst hii
      rw [htop]
      omega
    | succ m ih =>
      intro i hi
      have hi1 : (i + 1) + m = s.length := by omega
      have h2 := ih (i + 1) hi1
      have h3 : r i < r (i + 1) := hmono i (i + 1) (by omega) (Nat.lt_succ_self i)
      omega
  have h_loc_20246 : ∀ i : ℕ, i ≤ s.length → r i = i := by
    intro i hi
    have h1 := h_loc_9869 i hi
    have h2 := h_loc_8762 (s.length - i) i (by omega)
    omega
  intro i hi hc
  obtain ⟨x, hx⟩ := (hsupp i hi).mpr ⟨i, hi, h_loc_20246 i hi.le⟩
  rw [hc] at hx
  exact not_mem_support_comap_top _ x hx

theorem affine_blowup_sequence_family.finite_type_scheme_reduction (B : affine_blowup_sequence_family.{u}) (hB : blowup_compatibility_of_affine_open B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    ∀ i : ℕ, i < (B k Y p).length → (B k Y p).center i ≠ ⊤ :=
  center_ne_top_of_compatible_1 (B k Y p) (hB k Y Y p p (𝟙 Y) (Category.id_comp p))

theorem resolution_family_condition (B : affine_blowup_sequence_family.{u}) : resolution_condition B := by
  intro h_loc_16264 hfe F hF k _ _ X f _ _ _ K _ _ _ _
  obtain ⟨W, c, g, h_loc_20194, h_arg_5363, h_arg_3878, h_arg_2391, h_loc_12729, h_arg_11525, h_arg_12075, h_arg_1162, h_arg_11366, h_arg_14363, h_loc_13102,
    h_arg_4202, h_arg_5191, h_arg_14520⟩ := base_change_stability_of_finite_type X f K
  have := h_loc_20194
  have := h_arg_5363
  have := h_arg_3878
  have := h_arg_2391
  have := h_loc_12729
  have := h_arg_11525
  have := h_arg_12075
  have := h_arg_1162
  have := h_arg_11366
  have := h_arg_14363
  have := h_loc_13102
  have := h_arg_4202
  have h0 : scheme_data_compatible (base_change_projection f K)
      ((F k X f).flat_pullback (base_change_projection f K)) (F k X f) :=
    flat_base_change_compatible _ _
  have hw : scheme_data_compatible g
      (((F k X f).flat_pullback (base_change_projection f K)).flat_pullback g)
      ((F k X f).flat_pullback (base_change_projection f K)) :=
    flat_base_change_compatible _ _
  have hcomp := hw.comp h0
  rw [h_arg_14520] at hcomp
  have h_le_4259 : scheme_data_compatible c (B k W (c ≫ f)) (F k X f) :=
    hF k X f W (c ≫ f) c rfl AlgebraicGeometry.Surjective.surj
  have backward_orbit_weight_2 : scheme_data_compatible (base_change_projection (c ≫ f) K)
      (B K (stable_under_base_changed_endomorphism (c ≫ f) K) (base_change_projection_2 (c ≫ f) K)) (B k W (c ≫ f)) :=
    hfe k W (c ≫ f) K
  have h_loc_16419 := hcomp.plane_interpolation_bound (backward_orbit_weight_2.comp h_le_4259)
  have h_loc_21428 := affine_blowup_sequence_family.finite_type_scheme_reduction B h_loc_16264 K (stable_under_base_changed_endomorphism (c ≫ f) K)
      (base_change_projection_2 (c ≫ f) K)
  have h_loc_5482 := (BlowupSequence_1.isomorphic_blowup_sequences.compatible_blowup_step h_loc_16419).trans (BlowupSequence_1.compatible_step_of_nontrivial_centers _ h_loc_21428)
  have h₂ : scheme_data_compatible g (B K (stable_under_base_changed_endomorphism (c ≫ f) K) (base_change_projection_2 (c ≫ f) K))
      (F K (stable_under_base_changed_endomorphism f K) (base_change_projection_2 f K)) :=
    hF K (stable_under_base_changed_endomorphism f K) (base_change_projection_2 f K) (stable_under_base_changed_endomorphism (c ≫ f) K)
      (base_change_projection_2 (c ≫ f) K) g h_arg_5191 AlgebraicGeometry.Surjective.surj
  have hdesc := scheme_data_compatible.ten_variable_degree_induction hw.compatible_blowup_step h₂ h_loc_5482
  exact h0.compatible_blowup_step_1.finite_blowup_sequence_of_relation hdesc

end SchemeGeometry_7

end
