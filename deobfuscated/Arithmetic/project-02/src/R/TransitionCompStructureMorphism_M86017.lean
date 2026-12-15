import Mathlib
import R.LiftUnique_M92452
import R.CompatibleBlowupStep_M30114
import R.StageIndexLeOfMatchingCenters_M40107
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem ideal_sheaf_image_top {S X : Scheme.{u}} (σ : S ⟶ X) :
    ideal_sheaf_image_1 σ (⊤ : S.IdealSheafData) = ⊤ := by
  have hemp : IsEmpty ↥(⊤ : S.IdealSheafData).subscheme := inferInstance
  have hqc : QuasiCompact ((⊤ : S.IdealSheafData).subschemeι ≫ σ) := by
    constructor
    intro U _ _
    convert isCompact_empty
    exact Set.eq_empty_of_isEmpty _
  rw [ideal_sheaf_image_eq_kernel, ← Scheme.IdealSheafData.support_eq_bot_iff]
  have hs := Scheme.Hom.support_ker ((⊤ : S.IdealSheafData).subschemeι ≫ σ)
  rw [Set.range_eq_empty, closure_empty] at hs
  refine SetLike.coe_injective ?_
  rw [hs]
  simp

private theorem ideal_sheaf_image_eq_top_iff {S X : Scheme.{u}} (σ : S ⟶ X) [IsClosedImmersion σ]
    (I : S.IdealSheafData) : ideal_sheaf_image_1 σ I = ⊤ ↔ I = ⊤ := by
  constructor
  · intro hI
    have h2 : (ideal_sheaf_image_1 σ I).comap σ = I := comap_pushforward_closed σ I
    rw [hI] at h2
    rw [← h2]
    simp
  · rintro rfl
    exact ideal_sheaf_image_top σ

private theorem transition_comp_structure_morphism_2 {Sc : Scheme.{u}} (t : BlowupSequence_1 Sc) {a a' : ℕ} (ha : a = a') :
    eqToHom (congrArg t.extend_by_product ha) ≫ t.structure_morphism_to_spec a' = t.structure_morphism_to_spec a := by
  subst ha
  simp

private theorem tower_square_transport {Sc A C : Scheme.{u}} (t : BlowupSequence_1 Sc) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.extend_by_product b) (f : A ⟶ t.extend_by_product a) (u : C ⟶ A)
    (H : g ≫ t.exists_prime_le_of_derivative_det_not_mem hab = u ≫ f) :
    (g ≫ eqToHom (congrArg t.extend_by_product hb)) ≫ t.exists_prime_le_of_derivative_det_not_mem hab'
      = u ≫ (f ≫ eqToHom (congrArg t.extend_by_product ha)) := by
  subst ha
  subst hb
  simpa using H

private theorem closed_immersion_transport {Sc A : Scheme.{u}} (t : BlowupSequence_1 Sc) {a a' : ℕ}
    (ha : a = a') (f : A ⟶ t.extend_by_product a) (hf : IsClosedImmersion f) :
    IsClosedImmersion (f ≫ eqToHom (congrArg t.extend_by_product ha)) := by
  subst ha
  simpa using hf

private theorem center_image_transport {Sc A : Scheme.{u}} (t : BlowupSequence_1 Sc)
    (I : A.IdealSheafData) {a a' : ℕ} (ha : a = a') (f : A ⟶ t.extend_by_product a)
    (hf : t.center a = ideal_sheaf_image_1 f I) :
    t.center a' = ideal_sheaf_image_1 (f ≫ eqToHom (congrArg t.extend_by_product ha)) I := by
  subst ha
  simpa using hf

private theorem ker_transform_transport {Sc A C : Scheme.{u}} (t : BlowupSequence_1 Sc)
    {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.extend_by_product b) (f : A ⟶ t.extend_by_product a)
    (H : g.ker = transform_ideal_sheaf (t.exists_prime_le_of_derivative_det_not_mem hab) (t.center a) f.ker) :
    (g ≫ eqToHom (congrArg t.extend_by_product hb)).ker
      = transform_ideal_sheaf (t.exists_prime_le_of_derivative_det_not_mem hab') (t.center a') (f ≫ eqToHom (congrArg t.extend_by_product ha)).ker := by
  subst ha
  subst hb
  simpa using H

theorem compatible_blowup_step_of_sequence {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : BlowupSequence_1 S) (t : BlowupSequence_1 X)
    (hN : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.extend_by_product i))
    (h : blowup_sequences_compatible j B t) :
    blowup_sequences_compatible j B.compatible_blowup_step t.compatible_blowup_step := by
  obtain ⟨hlen, σ, hci, h0, hsq, center_eq_comap_1, exists_det_difference_representation⟩ := h
  have standard_coordinate_data : ∀ i : ℕ, i < B.length → (B.center i = ⊤ ↔ t.center i = ⊤) := by
    intro i hi
    have := hci i hi.le
    rw [center_eq_comap_1 i hi]
    exact (ideal_sheaf_image_eq_top_iff (σ i hi.le) (B.center i)).symm
  have h_loc_15798 : B.blowup_stage_index = t.blowup_stage_index :=
    BlowupSequence_1.blowup_stage_index_eq B t hlen standard_coordinate_data
  have h_loc_364 : B.blowup_length = t.blowup_length :=
    BlowupSequence_1.blowup_length_congr B t hlen standard_coordinate_data
  have h_loc_15107 : ∀ i : ℕ, B.blowup_stage_index i = t.blowup_stage_index i := fun i => congrFun h_loc_15798 i
  have h_loc_3218 : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B.length),
      σ b hb ≫ t.exists_prime_le_of_derivative_det_not_mem hab = B.exists_prime_le_of_derivative_det_not_mem hab ≫ σ a (le_trans hab hb) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
        intro hb
        rw [t.tower_transition_self, B.tower_transition_self, Category.comp_id, Category.id_comp]
    | succ b hab ih =>
        intro hb
        have hbl : b < B.length := hb
        have e1 : t.transition_map b ≫ t.exists_prime_le_of_derivative_det_not_mem hab = t.exists_prime_le_of_derivative_det_not_mem (le_trans hab (Nat.le_succ b)) := by
          rw [BlowupSequence_1.transition_map_eq_descend]
          exact t.transition_comp_1 hab (Nat.le_succ b)
        have e2 : B.transition_map b ≫ B.exists_prime_le_of_derivative_det_not_mem hab = B.exists_prime_le_of_derivative_det_not_mem (le_trans hab (Nat.le_succ b)) := by
          rw [BlowupSequence_1.transition_map_eq_descend]
          exact B.transition_comp_1 hab (Nat.le_succ b)
        rw [← e1, ← Category.assoc, hsq b hbl, Category.assoc, ih hbl.le, ← Category.assoc, e2]
  have h_loc_4400 : ∀ (i : ℕ) (hi : i ≤ B.length),
      σ i hi ≫ t.structure_morphism_to_spec i = B.structure_morphism_to_spec i ≫ j := by
    intro i hi
    have hd := h_loc_3218 0 i (Nat.zero_le i) hi
    rw [BlowupSequence_1.structure_morphism_eq_descend, BlowupSequence_1.structure_morphism_eq_descend, ← Category.assoc (σ i hi), hd]
    simp only [Category.assoc, h0]
  have key : ∀ (a c : ℕ) (hac : a + 1 ≤ c), (∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤) →
      ∀ (hc : c ≤ B.length) (ha : a < B.length),
      (σ c hc).ker
        = transform_ideal_sheaf (t.exists_prime_le_of_derivative_det_not_mem (Nat.le_of_succ_le hac)) (t.center a) (σ a ha.le).ker := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ hc ha
        have hk := exists_det_difference_representation a ha
        rw [BlowupSequence_1.transition_map_eq_descend] at hk
        exact hk
    | succ c hac ih =>
        intro htop hc ha
        have nonvanishing_on_closed_ball_of_frequently : c < B.length := hc
        have hc' : c ≤ B.length := le_of_lt nonvanishing_on_closed_ball_of_frequently
        have h_loc_13896 : ∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤ :=
          fun d exists_normalized_moment_derivative has_deriv_at_linear_mul_difference => htop d exists_normalized_moment_derivative (Nat.lt_succ_of_lt has_deriv_at_linear_mul_difference)
        have h_loc_1833 : t.center c = ⊤ := htop c hac (Nat.lt_succ_self c)
        have : IsLocallyNoetherian (t.extend_by_product c) := hN c (by omega)
        have : IsLocallyNoetherian (t.extend_by_product (c + 1)) := hN (c + 1) (by omega)
        have h_loc_15080 := ih h_loc_13896 hc' ha
        have hk := exists_det_difference_representation c nonvanishing_on_closed_ball_of_frequently
        rw [h_loc_1833, transform_top_eq_comap (t.transition_map c) ((σ c nonvanishing_on_closed_ball_of_frequently.le).ker), h_loc_15080] at hk
        have hiso : IsIso (t.transition_map c) := by
          have hB := t.transition_is_blowup c (by omega)
          rw [h_loc_1833] at hB
          exact hB.is_iso_of_top_ideal
        have hbl : ideal_morphism_condition (t.exists_prime_le_of_derivative_det_not_mem (Nat.le_of_succ_le hac)) (t.center a) := by
          have : IsIso (t.exists_prime_le_of_derivative_det_not_mem hac) := t.transition_iso_of_trivial_centers hac (by omega) h_loc_13896
          have hB : ideal_morphism_condition (t.transition_map a) (t.center a) := t.transition_is_blowup a (by omega)
          have hcomp := hB.blowup_compatible_of_iso (asIso (t.exists_prime_le_of_derivative_det_not_mem hac))
          have heq2 : (asIso (t.exists_prime_le_of_derivative_det_not_mem hac)).hom ≫ t.transition_map a
              = t.exists_prime_le_of_derivative_det_not_mem (Nat.le_of_succ_le hac) := by
            rw [BlowupSequence_1.transition_map_eq_descend]
            exact t.transition_comp_1 (Nat.le_succ a) hac
          rw [heq2] at hcomp
          exact hcomp
        have heq : t.transition_map c ≫ t.exists_prime_le_of_derivative_det_not_mem (Nat.le_of_succ_le hac)
            = t.exists_prime_le_of_derivative_det_not_mem (Nat.le_of_succ_le (le_trans hac (Nat.le_succ c))) := by
          rw [BlowupSequence_1.transition_map_eq_descend]
          exact t.transition_comp_1 (Nat.le_of_succ_le hac) (Nat.le_succ c)
        rw [hk, ← transform_comp_iso_1 (t.transition_map c) (t.exists_prime_le_of_derivative_det_not_mem (Nat.le_of_succ_le hac))
          (t.center a) ((σ a ha.le).ker) hbl, heq]
  have h1 : ∀ (i : ℕ) (hi : i ≤ B.blowup_length),
      IsClosedImmersion (σ (B.blowup_stage_index i) (B.stage_index_le_length hi) ≫
        eqToHom (congrArg t.extend_by_product (h_loc_15107 i))) := by
    intro i hi
    exact closed_immersion_transport t (h_loc_15107 i) _ (hci _ _)
  have h2 : (σ (B.blowup_stage_index 0) (B.stage_index_le_length (Nat.zero_le B.blowup_length)) ≫
      eqToHom (congrArg t.extend_by_product (h_loc_15107 0))) ≫ t.compatible_blowup_step.isoZero.hom
      = B.compatible_blowup_step.isoZero.hom ≫ j := by
    simp only [BlowupSequence_1.compatible_step_iso_zero, BlowupSequence_1.initial_stage_iso_hom]
    rw [Category.assoc, transition_comp_structure_morphism_2 t (h_loc_15107 0)]
    exact h_loc_4400 (B.blowup_stage_index 0) (B.stage_index_le_length (Nat.zero_le B.blowup_length))
  have h3 : ∀ (i : ℕ) (hi : i < B.blowup_length),
      (σ (B.blowup_stage_index (i + 1)) (B.stage_index_le_length hi) ≫
          eqToHom (congrArg t.extend_by_product (h_loc_15107 (i + 1)))) ≫ t.compatible_blowup_step.transition_map i
        = B.compatible_blowup_step.transition_map i ≫
          (σ (B.blowup_stage_index i) (B.stage_index_le_length (le_of_lt hi)) ≫
            eqToHom (congrArg t.extend_by_product (h_loc_15107 i))) := by
    intro i hi
    simp only [BlowupSequence_1.transition_map_eq_descent]
    exact tower_square_transport t (h_loc_15107 i) (h_loc_15107 (i + 1))
      (B.blowup_stage_monotone (Nat.le_succ i) : B.blowup_stage_index i ≤ B.blowup_stage_index (i + 1))
      (t.blowup_stage_monotone (Nat.le_succ i) : t.blowup_stage_index i ≤ t.blowup_stage_index (i + 1)) _ _ _
      (h_loc_3218 (B.blowup_stage_index i) (B.blowup_stage_index (i + 1))
        (B.blowup_stage_monotone (Nat.le_succ i) : B.blowup_stage_index i ≤ B.blowup_stage_index (i + 1))
        (B.stage_index_le_length hi))
  have h4 : ∀ (i : ℕ) (hi : i < B.blowup_length),
      t.compatible_blowup_step.center i = ideal_sheaf_image_1 (σ (B.blowup_stage_index i) (B.stage_index_le_length (le_of_lt hi)) ≫
        eqToHom (congrArg t.extend_by_product (h_loc_15107 i))) (B.compatible_blowup_step.center i) := by
    intro i hi
    simp only [BlowupSequence_1.compressed_center_eq]
    exact center_image_transport t (B.center (B.blowup_stage_index i)) (h_loc_15107 i) _
      (center_eq_comap_1 (B.blowup_stage_index i) (B.blowup_stage_lt_length hi))
  have h5 : ∀ (i : ℕ) (hi : i < B.blowup_length),
      (σ (B.blowup_stage_index (i + 1)) (B.stage_index_le_length hi) ≫
          eqToHom (congrArg t.extend_by_product (h_loc_15107 (i + 1)))).ker
        = transform_ideal_sheaf (t.compatible_blowup_step.transition_map i) (t.compatible_blowup_step.center i)
          (σ (B.blowup_stage_index i) (B.stage_index_le_length (le_of_lt hi)) ≫
            eqToHom (congrArg t.extend_by_product (h_loc_15107 i))).ker := by
    intro i hi
    have h_loc_713 : ∀ d : ℕ, B.blowup_stage_index i + 1 ≤ d → d < B.blowup_stage_index (i + 1) → t.center d = ⊤ := by
      intro d exists_normalized_moment_derivative has_deriv_at_linear_mul_difference
      have h_lt_278 : d < B.length := lt_of_lt_of_le has_deriv_at_linear_mul_difference (B.stage_index_le_length hi)
      exact (standard_coordinate_data d h_lt_278).1 (B.center_top_between_stages (Nat.lt_of_succ_le exists_normalized_moment_derivative) has_deriv_at_linear_mul_difference)
    simp only [BlowupSequence_1.transition_map_eq_descent, BlowupSequence_1.compressed_center_eq]
    exact ker_transform_transport t (h_loc_15107 i) (h_loc_15107 (i + 1))
      (B.blowup_stage_monotone (Nat.le_succ i))
      (t.blowup_stage_monotone (Nat.le_succ i)) _ _
      (key (B.blowup_stage_index i) (B.blowup_stage_index (i + 1)) (B.blowup_stage_index_strict_mono i) h_loc_713
        (B.stage_index_le_length hi) (B.blowup_stage_lt_length hi))
  exact ⟨h_loc_364, fun i hi => σ (B.blowup_stage_index i) (B.stage_index_le_length hi) ≫
    eqToHom (congrArg t.extend_by_product (h_loc_15107 i)), h1, h2, h3, h4, h5⟩

end SchemeGeometry_7
