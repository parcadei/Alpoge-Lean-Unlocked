import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.IdealSheafPullbackEqComap_M66304
import R.TransformPullbackCompatibility_M83154
import R.IdealImageFlatBaseChange_M73430
import R.PlaneInterpolationBound_M40628
import R.KernelFlatBaseChange_M04974
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry_7

private theorem flat_of_pullback {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : AlgebraicGeometry.Flat d) :
    AlgebraicGeometry.Flat a := by
  have := hd
  have : AlgebraicGeometry.Flat (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

private theorem closed_immersion_of_pullback {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : IsClosedImmersion d) : IsClosedImmersion a := by
  have := hd
  have : IsClosedImmersion (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

theorem square_parameter_condition {S X : Scheme.{u}} (s : BlowupSequence_1 S) (t : BlowupSequence_1 X)
    (L : ℕ) (j : S ⟶ X) (σ : ∀ i : ℕ, i ≤ L → (s.extend_by_product i ⟶ t.extend_by_product i))
    (house_zero_2 : σ 0 (Nat.zero_le _) ≫ t.isoZero.hom = s.isoZero.hom ≫ j)
    (exists_square_parameter_configuration : ∀ i : ℕ, ∀ hi : i < L,
      σ (i + 1) hi ≫ t.transition_map i = s.transition_map i ≫ σ i hi.le) :
    ∀ b : ℕ, ∀ hb : b ≤ L, σ b hb ≫ t.structure_morphism_to_spec b = s.structure_morphism_to_spec b ≫ j := by
  intro b
  induction b with
  | zero =>
    intro hb
    rw [BlowupSequence_1.structure_morphism_zero, BlowupSequence_1.structure_morphism_zero]
    exact house_zero_2
  | succ n ih =>
    intro hb
    have hn : n < L := hb
    have h1 := exists_square_parameter_configuration n hn
    rw [BlowupSequence_1.structure_morphism_succ_1, BlowupSequence_1.structure_morphism_succ_1, ← Category.assoc, h1,
      Category.assoc, ih hn.le, Category.assoc]

namespace blowup_sequences_compatible

theorem blowup_sequence_pullback_compatible {S X S' X' : Scheme.{u}}
    (j : S ⟶ X) (j' : S' ⟶ X') (g : X' ⟶ X) (p : S' ⟶ S)
    [IsClosedImmersion j] [IsClosedImmersion j'] [AlgebraicGeometry.Flat g]
    (hsq : IsPullback j' p g j)
    (s : BlowupSequence_1 S) (t : BlowupSequence_1 X) (s' : BlowupSequence_1 S') (t' : BlowupSequence_1 X')
    (h_loc_7548 : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.extend_by_product i))
    (h_arg_6335 : ∀ i : ℕ, i ≤ t'.length → IsLocallyNoetherian (t'.extend_by_product i))
    (h_loc_12400 : blowup_sequences_compatible j s t)
    (hs' : scheme_data_compatible p s' s)
    (ht' : scheme_data_compatible g t' t) :
    blowup_sequences_compatible j' s' t' := by
  obtain ⟨h_loc_842, σ, h_arg_14451, h_le_6533, h_arg_962, h_arg_12559, h_arg_5365⟩ := h_loc_12400
  obtain ⟨h_loc_9391, τ, h_le_4907, h_loc_10386, h_arg_10235⟩ := hs'
  obtain ⟨h_arg_8411, ρ, h_lt_505, h_arg_3184, h_arg_1387⟩ := ht'
  have hA : ∀ i : ℕ, i ≤ s'.length → i ≤ s.length := fun i hi => by omega
  have hB : ∀ i : ℕ, i ≤ s'.length → i ≤ t'.length := fun i hi => by omega
  have WittCoordinateLift := tower_map_compatibility g t' t t'.length ρ h_lt_505 h_arg_3184
  have Ps := tower_map_compatibility p s' s s'.length τ h_le_4907 h_loc_10386
  have h_loc_10511 := square_parameter_condition s t s.length j σ h_le_6533 h_arg_962
  have h_loc_16065 : ∀ i : ℕ, ∀ hi : i ≤ t'.length, AlgebraicGeometry.Flat (ρ i hi) := fun i hi =>
    flat_of_pullback (WittCoordinateLift i hi) inferInstance
  have hw : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      (τ i hi ≫ σ i (hA i hi)) ≫ t.structure_morphism_to_spec i = (s'.structure_morphism_to_spec i ≫ j') ≫ g := by
    intro i hi
    rw [Category.assoc, h_loc_10511 i (hA i hi), ← Category.assoc, (Ps i hi).w, Category.assoc,
      ← hsq.w, Category.assoc]
  obtain ⟨σ', h_loc_11049, h_arg_8207⟩ :
      ∃ σ' : ∀ i : ℕ, i ≤ s'.length → (s'.extend_by_product i ⟶ t'.extend_by_product i),
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ ρ i (hB i hi) = τ i hi ≫ σ i (hA i hi)) ∧
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ t'.structure_morphism_to_spec i = s'.structure_morphism_to_spec i ≫ j') :=
    ⟨fun i hi => (WittCoordinateLift i (hB i hi)).lift (τ i hi ≫ σ i (hA i hi)) (s'.structure_morphism_to_spec i ≫ j') (hw i hi),
      fun i hi => (WittCoordinateLift i (hB i hi)).lift_fst _ _ (hw i hi),
      fun i hi => (WittCoordinateLift i (hB i hi)).lift_snd _ _ (hw i hi)⟩
  have mul_self_eq_zero_1 : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      IsPullback (σ' i hi) (τ i hi) (ρ i (hB i hi)) (σ i (hA i hi)) := by
    intro i hi
    refine IsPullback.of_right ?_ (h_loc_11049 i hi) (WittCoordinateLift i (hB i hi)).flip
    rw [h_arg_8207 i hi, h_loc_10511 i (hA i hi)]
    exact ((Ps i hi).flip).paste_horiz hsq
  have h_loc_18304 : ∀ i : ℕ, ∀ hi : i ≤ s'.length, IsClosedImmersion (σ' i hi) := fun i hi =>
    closed_immersion_of_pullback (mul_self_eq_zero_1 i hi) (h_arg_14451 i (hA i hi))
  have hzero' : σ' 0 (Nat.zero_le _) ≫ t'.isoZero.hom = s'.isoZero.hom ≫ j' := by
    have h := h_arg_8207 0 (Nat.zero_le _)
    rwa [BlowupSequence_1.structure_morphism_zero, BlowupSequence_1.structure_morphism_zero] at h
  have h_loc_3723 : ∀ i : ℕ, ∀ hi : i < s'.length,
      σ' (i + 1) hi ≫ t'.transition_map i = s'.transition_map i ≫ σ' i hi.le := by
    intro i hi
    have exists_strip_exp_power : i < t'.length := by omega
    have his : i < s.length := by omega
    refine (WittCoordinateLift i (hB i hi.le)).hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [← (h_arg_3184 i exists_strip_exp_power).w, h_loc_11049 i hi.le, ← Category.assoc, h_loc_11049 (i + 1) hi,
        Category.assoc, h_arg_962 i his, ← Category.assoc, (h_loc_10386 i hi).w, Category.assoc]
    · simp only [Category.assoc]
      rw [← BlowupSequence_1.structure_morphism_succ_1, h_arg_8207 (i + 1) hi, h_arg_8207 i hi.le,
        BlowupSequence_1.structure_morphism_succ_1, Category.assoc]
  have h_loc_23425 : ∀ i : ℕ, ∀ hi : i < s'.length,
      t'.center i = ideal_sheaf_image_1 (σ' i hi.le) (s'.center i) := by
    intro i hi
    have exists_strip_exp_power : i < t'.length := by omega
    have his : i < s.length := by omega
    have := h_arg_14451 i (hA i hi.le)
    have : QuasiCompact (σ i (hA i hi.le)) := inferInstance
    have := h_loc_16065 i (hB i hi.le)
    rw [h_arg_1387 i exists_strip_exp_power, h_arg_10235 i hi, h_arg_12559 i his, ← ideal_map_eq_image, ← ideal_map_eq_image]
    exact ideal_image_flat_base_change (mul_self_eq_zero_1 i hi.le).flip (s.center i)
  have h_loc_19213 : ∀ i : ℕ, ∀ hi : i < s'.length,
      (σ' (i + 1) hi).ker =
        transform_ideal_sheaf (t'.transition_map i) (t'.center i) (σ' i hi.le).ker := by
    intro i hi
    have exists_strip_exp_power : i < t'.length := by omega
    have his : i < s.length := by omega
    have h_lt_951 : i < t.length := by omega
    have := h_arg_14451 i (hA i hi.le)
    have := h_arg_14451 (i + 1) (hA (i + 1) hi)
    have := h_loc_18304 i hi.le
    have := h_loc_18304 (i + 1) hi
    have := h_loc_16065 i (hB i hi.le)
    have := h_loc_16065 (i + 1) (hB (i + 1) hi)
    have : IsLocallyNoetherian (t.extend_by_product (i + 1)) := h_loc_7548 (i + 1) (by omega)
    have : IsLocallyNoetherian (t'.extend_by_product (i + 1)) := h_arg_6335 (i + 1) (by omega)
    rw [kernel_flat_base_change (mul_self_eq_zero_1 (i + 1) hi).flip,
      kernel_flat_base_change (mul_self_eq_zero_1 i hi.le).flip, h_arg_5365 i his, h_arg_1387 i exists_strip_exp_power]
    exact transform_pullback_compatibility (t.transition_map i)
      (ρ i (hB i hi.le)) (t'.transition_map i) (ρ (i + 1) (hB (i + 1) hi)) (h_arg_3184 i exists_strip_exp_power)
      (t.center i) (σ i (hA i hi.le)).ker (t.transition_is_blowup i h_lt_951)
  have hlen : s'.length = t'.length := by omega
  exact And.intro hlen (Exists.intro σ' ⟨h_loc_18304, hzero', h_loc_3723, h_loc_23425, h_loc_19213⟩)

end blowup_sequences_compatible

end SchemeGeometry_7
