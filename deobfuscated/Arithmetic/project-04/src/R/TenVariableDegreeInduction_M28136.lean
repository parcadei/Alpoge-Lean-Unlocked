import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.PlacesOverSamePlace_M49179
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

variable {W Y : Scheme.{u}}

private theorem flat_of_pullback {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Flat h) : AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq.flip hh

private theorem pullback_fst_surjective {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Surjective h) : AlgebraicGeometry.Surjective p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) sq.flip hh

theorem tower_map_of_compatible_components (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] (t : BlowupSequence_1 W) (s : BlowupSequence_1 Y) (L : ℕ)
    (γ : ∀ i : ℕ, i ≤ L → (t.extend_by_product i ⟶ s.extend_by_product i))
    (house_zero_2 : γ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hsq : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (γ (i + 1) hi) (t.transition_map i) (s.transition_map i) (γ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L,
      AlgebraicGeometry.Flat (γ i hi) ∧ AlgebraicGeometry.Surjective (γ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have sq_le_sum_coeff_mul_sum_norm : IsPullback (γ 0 hi) t.isoZero.hom s.isoZero.hom g :=
      (IsPullback.of_horiz_isIso (CommSq.mk house_zero_2.symm)).flip
    exact ⟨flat_of_pullback sq_le_sum_coeff_mul_sum_norm inferInstance, pullback_fst_surjective sq_le_sum_coeff_mul_sum_norm inferInstance⟩
  | succ n ih =>
    intro hi
    have hn : n < L := hi
    obtain ⟨hf, hs⟩ := ih hn.le
    exact ⟨flat_of_pullback (hsq n hn) hf, pullback_fst_surjective (hsq n hn) hs⟩

structure BlowupStageComparison (t₁ t₂ : BlowupSequence_1 W) (s₁ s₂ : BlowupSequence_1 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ⟶ s₁.extend_by_product i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.extend_by_product i ⟶ s₂.extend_by_product i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ≅ t₂.extend_by_product i)) (i : ℕ) where
  iso : s₁.extend_by_product i ≅ s₂.extend_by_product i
  compat : ∀ hi : i ≤ L, γ₁ i hi ≫ iso.hom = (φ i hi).hom ≫ γ₂ i hi

structure BlowupSequenceComparison (g : W ⟶ Y) (t₁ t₂ : BlowupSequence_1 W) (s₁ s₂ : BlowupSequence_1 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ⟶ s₁.extend_by_product i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.extend_by_product i ⟶ s₂.extend_by_product i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ≅ t₂.extend_by_product i)) : Prop where
  source_transition_condition : ∀ i : ℕ, i < L → ideal_morphism_condition (s₁.transition_map i) (s₁.center i)
  right_transition_condition : ∀ i : ℕ, i < L → ideal_morphism_condition (s₂.transition_map i) (s₂.center i)
  center_eq_comap : ∀ i : ℕ, ∀ hi : i < L, t₁.center i = (s₁.center i).comap (γ₁ i hi.le)
  right_center_eq_comap : ∀ i : ℕ, ∀ hi : i < L, t₂.center i = (s₂.center i).comap (γ₂ i hi.le)
  flat_comparison : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Flat (γ₁ i hi)
  left_step_compatibility : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₁ (i + 1) hi) (t₁.transition_map i) (s₁.transition_map i) (γ₁ i hi.le)
  right_step_compatibility : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₂ (i + 1) hi) (t₂.transition_map i) (s₂.transition_map i) (γ₂ i hi.le)
  left_initial_commutes : γ₁ 0 (Nat.zero_le _) ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g
  right_initial_commutes : γ₂ 0 (Nat.zero_le _) ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g
  surjective_comparison : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (γ₁ i hi)
  target_transition_condition : ∀ i : ℕ, i < L → ideal_morphism_condition (t₁.transition_map i) (t₁.center i)
  center_comap_iso : ∀ i : ℕ, ∀ hi : i < L, (t₂.center i).comap (φ i hi.le).hom = t₁.center i
  initial_iso_commutes : (φ 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom
  tower_iso_step : ∀ i : ℕ, ∀ hi : i < L,
    (φ (i + 1) hi).hom ≫ t₂.transition_map i = t₁.transition_map i ≫ (φ i hi.le).hom

theorem tower_iso_compatibility_1 {g : W ⟶ Y} {t₁ t₂ : BlowupSequence_1 W} {s₁ s₂ : BlowupSequence_1 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ⟶ s₁.extend_by_product i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.extend_by_product i ⟶ s₂.extend_by_product i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ≅ t₂.extend_by_product i)}
    (hd : BlowupSequenceComparison g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    ∀ hi : (0 : ℕ) ≤ L,
      γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom = (φ 0 hi).hom ≫ γ₂ 0 hi := by
  intro hi
  have h1 : γ₁ 0 hi ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g := hd.left_initial_commutes
  have h2 : γ₂ 0 hi ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g := hd.right_initial_commutes
  have h3 : (φ 0 hi).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom := hd.initial_iso_commutes
  have key : (γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom) ≫ s₂.isoZero.hom
      = ((φ 0 hi).hom ≫ γ₂ 0 hi) ≫ s₂.isoZero.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, h2, ← Category.assoc, h3]
  exact (cancel_mono s₂.isoZero.hom).mp key

def tower_iso_of_stage_isos {g : W ⟶ Y} {t₁ t₂ : BlowupSequence_1 W} {s₁ s₂ : BlowupSequence_1 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ⟶ s₁.extend_by_product i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.extend_by_product i ⟶ s₂.extend_by_product i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ≅ t₂.extend_by_product i)}
    (hd : BlowupSequenceComparison g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    BlowupStageComparison t₁ t₂ s₁ s₂ L γ₁ γ₂ φ 0 where
  iso := s₁.isoZero ≪≫ s₂.isoZero.symm
  compat := tower_iso_compatibility_1 hd

theorem BlowupStageComparison.stage_iso_compatibility {g : W ⟶ Y} {t₁ t₂ : BlowupSequence_1 W} {s₁ s₂ : BlowupSequence_1 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ⟶ s₁.extend_by_product i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.extend_by_product i ⟶ s₂.extend_by_product i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ≅ t₂.extend_by_product i)}
    (hd : BlowupSequenceComparison g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : BlowupStageComparison t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    (s₂.center i).comap st.iso.hom = s₁.center i := by
  have := hd.flat_comparison i hi.le
  have := hd.surjective_comparison i hi.le
  refine FlatSchemeMorphism.places_over_same_place (γ₁ i hi.le) _ _ ?_
  rw [← Scheme.IdealSheafData.comap_comp, st.compat hi.le, Scheme.IdealSheafData.comap_comp,
    ← hd.right_center_eq_comap i hi, hd.center_comap_iso i hi]
  exact hd.center_eq_comap i hi

theorem BlowupStageComparison.tower_map_congr {g : W ⟶ Y} {t₁ t₂ : BlowupSequence_1 W} {s₁ s₂ : BlowupSequence_1 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ⟶ s₁.extend_by_product i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.extend_by_product i ⟶ s₂.extend_by_product i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ≅ t₂.extend_by_product i)}
    (hd : BlowupSequenceComparison g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : BlowupStageComparison t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.extend_by_product (i + 1) ≅ s₂.extend_by_product (i + 1),
      e.hom ≫ s₂.transition_map i ≫ st.iso.inv = s₁.transition_map i := by
  have h2 := (hd.right_transition_condition i hi).ideal_morphism_comp_iso st.iso.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [BlowupStageComparison.stage_iso_compatibility hd hi st] at h2
  exact (hd.source_transition_condition i hi).uniformization_comparison_of_kernel_and_action h2

theorem BlowupStageComparison.exists_tower_iso_family {t₁ t₂ : BlowupSequence_1 W} {s₁ s₂ : BlowupSequence_1 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ⟶ s₁.extend_by_product i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.extend_by_product i ⟶ s₂.extend_by_product i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ≅ t₂.extend_by_product i)}
    {i : ℕ} (st : BlowupStageComparison t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i)
    (e : s₁.extend_by_product (i + 1) ≅ s₂.extend_by_product (i + 1))
    (he : e.hom ≫ s₂.transition_map i ≫ st.iso.inv = s₁.transition_map i) :
    e.hom ≫ s₂.transition_map i = s₁.transition_map i ≫ st.iso.hom := by
  rw [← he]
  simp

private def initial_stage_iso {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) (i : ℕ) (hi : i ≤ 0) : A i ≅ B i :=
  Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j)) (Nat.le_zero.mp hi)) x

private theorem initial_stage_iso_zero {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) {hi : (0 : ℕ) ≤ 0} :
    initial_stage_iso x 0 hi = x := rfl

private def extend_stage_iso {A B : ℕ → Scheme.{u}} (N : ℕ) (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i))
    (x : A (N + 1) ≅ B (N + 1)) (i : ℕ) (hi : i ≤ N + 1) : A i ≅ B i :=
  if h : i ≤ N then e i h
  else Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j))
    (Nat.le_antisymm hi (Nat.not_le.mp h))) x

private theorem extend_iso_of_le {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {i : ℕ} {hi : i ≤ N + 1}
    (h : i ≤ N) : extend_stage_iso N e x i hi = e i h := dif_pos h

private theorem extend_stage_iso_succ {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {hi : N + 1 ≤ N + 1} :
    extend_stage_iso N e x (N + 1) hi = x := dif_neg (Nat.not_succ_le_self N)

private theorem tower_iso_compatibility {g : W ⟶ Y} {t₁ t₂ : BlowupSequence_1 W} {s₁ s₂ : BlowupSequence_1 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ⟶ s₁.extend_by_product i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.extend_by_product i ⟶ s₂.extend_by_product i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.extend_by_product i ≅ t₂.extend_by_product i)}
    (hd : BlowupSequenceComparison g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) (N : ℕ) :
    ∀ hN : N ≤ L, ∃ e : ∀ i : ℕ, i ≤ N → (s₁.extend_by_product i ≅ s₂.extend_by_product i),
      ((e 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < N,
        (e (i + 1) hi).hom ≫ s₂.transition_map i = s₁.transition_map i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i ≤ N,
        γ₁ i (hi.trans hN) ≫ (e i hi).hom
          = (φ i (hi.trans hN)).hom ≫ γ₂ i (hi.trans hN)) := by
  induction N with
  | zero =>
    intro hN
    refine ⟨initial_stage_iso (A := fun i : ℕ => s₁.extend_by_product i) (B := fun i : ℕ => s₂.extend_by_product i)
      (s₁.isoZero ≪≫ s₂.isoZero.symm), ?_, ?_, ?_⟩
    · rw [initial_stage_iso_zero]
      simp
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [initial_stage_iso_zero]
      exact tower_iso_compatibility_1 hd (hi.trans hN)
  | succ N ih =>
    intro hN
    have h_loc_4797 : N < L := hN
    obtain ⟨e, h0, h_arg_11048, hc⟩ := ih h_loc_4797.le
    have h_loc_18406 : γ₁ N h_loc_4797.le ≫ (e N (Nat.le_refl N)).hom
        = (φ N h_loc_4797.le).hom ≫ γ₂ N h_loc_4797.le := hc N (Nat.le_refl N)
    let st : BlowupStageComparison t₁ t₂ s₁ s₂ L γ₁ γ₂ φ N :=
      { iso := e N (Nat.le_refl N)
        compat := fun _ => h_loc_18406 }
    obtain ⟨x, hx⟩ := BlowupStageComparison.tower_map_congr hd h_loc_4797 st
    have h_loc_14865 : x.hom ≫ s₂.transition_map N = s₁.transition_map N ≫ (e N (Nat.le_refl N)).hom :=
      BlowupStageComparison.exists_tower_iso_family st x hx
    refine ⟨extend_stage_iso (A := fun i : ℕ => s₁.extend_by_product i) (B := fun i : ℕ => s₂.extend_by_product i) N e x,
      ?_, ?_, ?_⟩
    · rw [extend_iso_of_le N e x (Nat.zero_le N)]
      exact h0
    · intro i hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [extend_iso_of_le N e x (Nat.succ_le_of_lt h), extend_iso_of_le N e x h.le]
        exact h_arg_11048 i h
      · obtain rfl : i = N := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) h
        rw [extend_stage_iso_succ, extend_iso_of_le _ _ _ (Nat.le_refl _)]
        exact h_loc_14865
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · have nonnegative_scale_3 : i ≤ N := Nat.lt_succ_iff.mp h
        rw [extend_iso_of_le N e x nonnegative_scale_3]
        exact hc i nonnegative_scale_3
      · obtain rfl : i = N + 1 := Nat.le_antisymm hi h
        rw [extend_stage_iso_succ]
        have ha : (γ₁ (N + 1) h_loc_4797 ≫ x.hom) ≫ s₂.transition_map N
            = t₁.transition_map N ≫ (φ N h_loc_4797.le).hom ≫ γ₂ N h_loc_4797.le := by
          rw [Category.assoc, h_loc_14865, ← Category.assoc, (hd.left_step_compatibility N h_loc_4797).w,
            Category.assoc, h_loc_18406]
        have hb : ((φ (N + 1) h_loc_4797).hom ≫ γ₂ (N + 1) h_loc_4797) ≫ s₂.transition_map N
            = t₁.transition_map N ≫ (φ N h_loc_4797.le).hom ≫ γ₂ N h_loc_4797.le := by
          rw [Category.assoc, (hd.right_step_compatibility N h_loc_4797).w, ← Category.assoc,
            hd.tower_iso_step N h_loc_4797, Category.assoc]
        have sum_auxiliary_coordinates_bound : (s₂.center N).comap
            (t₁.transition_map N ≫ (φ N h_loc_4797.le).hom ≫ γ₂ N h_loc_4797.le)
            = (t₁.center N).comap (t₁.transition_map N) := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
            ← hd.right_center_eq_comap N h_loc_4797, hd.center_comap_iso N h_loc_4797]
        have h_loc_21380 : ideal_sheaf_condition_3 ((s₂.center N).comap
            (t₁.transition_map N ≫ (φ N h_loc_4797.le).hom ≫ γ₂ N h_loc_4797.le)) := by
          rw [sum_auxiliary_coordinates_bound]
          exact (hd.target_transition_condition N h_loc_4797).1
        exact (hd.right_transition_condition N h_loc_4797).lift_unique_1 h_loc_21380 ha hb

theorem scheme_data_compatible.ten_variable_degree_induction {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : BlowupSequence_1 W} {s₁ s₂ : BlowupSequence_1 Y}
    (h₁ : scheme_data_compatible g t₁ s₁) (h₂ : scheme_data_compatible g t₂ s₂)
    (he : t₁.isomorphic_blowup_sequences t₂) : s₁.isomorphic_blowup_sequences s₂ := by
  obtain ⟨h_loc_17201, σ₁, h_arg_11943, h_arg_1824, h_arg_751⟩ := h₁
  obtain ⟨h_loc_6747, σ₂, h_arg_8979, h_arg_11419, h_arg_13282⟩ := h₂
  obtain ⟨h_arg_2764, φ, h_le_170, h_arg_6213, hφc⟩ := he
  have pairing_sub_left := tower_map_of_compatible_components g t₁ s₁ t₁.length σ₁ h_arg_11943 h_arg_1824
  have hd : BlowupSequenceComparison g t₁ t₂ s₁ s₂ t₁.length σ₁
      (fun i hi => σ₂ i (le_of_le_of_eq hi h_arg_2764)) φ := by
    refine ⟨fun i hi => s₁.transition_is_blowup i (by omega),
      fun i hi => s₂.transition_is_blowup i (by omega),
      h_arg_751, fun i hi => h_arg_13282 i (by omega),
      fun i hi => (pairing_sub_left i hi).1, h_arg_1824, fun i hi => h_arg_11419 i (by omega),
      h_arg_11943, h_arg_8979, fun i hi => (pairing_sub_left i hi).2,
      fun i hi => t₁.transition_is_blowup i hi, hφc, h_le_170, h_arg_6213⟩
  obtain ⟨e, h0, h_arg_11048, hc⟩ := tower_iso_compatibility hd t₁.length (Nat.le_refl _)
  refine ⟨by omega, fun i hi => e i (by omega), h0, ?_, ?_⟩
  · intro i hi
    exact h_arg_11048 i (by omega)
  · intro i hi
    have h_mem_2404 : i < t₁.length := by omega
    exact BlowupStageComparison.stage_iso_compatibility hd h_mem_2404
      { iso := e i h_mem_2404.le, compat := fun _ => hc i h_mem_2404.le }

end SchemeGeometry_7

end
