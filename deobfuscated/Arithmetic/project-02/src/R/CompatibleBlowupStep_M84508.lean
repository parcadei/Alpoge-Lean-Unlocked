import Mathlib
import R.LiftUnique_M92452
import R.CompatibleBlowupStep_M30114
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.PlaneInterpolationBound_M40628
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem support_nonempty_iff_ne_top {A : Scheme.{u}} (I : A.IdealSheafData) :
    (∃ x, x ∈ I.support) ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    rw [Scheme.IdealSheafData.support_top] at hx
    exact hx
  · intro eva_108
    by_contra hc
    push Not at hc
    exact eva_108 ((Scheme.IdealSheafData.support_eq_bot_iff I).mp
      (SetLike.ext fun x => iff_of_false (hc x) (fun hmem => hmem)))

private theorem comap_iso_eq_top_iff_1 {A B : Scheme.{u}} (e : A ≅ B) (J : B.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro blo_104
    have h1 : (J.comap e.hom).comap e.inv = J := by
      rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← h1, blo_104]
    simp
  · rintro rfl
    simp

namespace BlowupSequence_1

variable {X : Scheme.{u}}

theorem compressed_structure_morphism (s : BlowupSequence_1 X) (j : ℕ) :
    s.compatible_blowup_step.structure_morphism_to_spec j = s.structure_morphism_to_spec (s.blowup_stage_index j) := by
  have h0 : s.compatible_blowup_step.isoZero.hom = s.structure_morphism_to_spec (s.blowup_stage_index 0) := s.initial_stage_iso_hom
  rw [structure_morphism_eq_descend, reindexed_transition_eq, h0]
  exact s.transition_comp_structure_morphism (s.blowup_stage_monotone (Nat.zero_le j))

theorem exists_index_of_center_ne_top (s : BlowupSequence_1 X) {i : ℕ} (hi : i < s.length)
    (h : s.center i ≠ ⊤) :
    ∃ j, j < s.blowup_length ∧ s.blowup_stage_index j = i := by
  have hex : ∃ n, i < s.blowup_stage_index n :=
    ⟨s.blowup_length, by rw [s.blowup_stage_index_length]; exact hi⟩
  obtain ⟨n, hn1, hn2, hn3⟩ :
      ∃ n, i < s.blowup_stage_index n ∧ (∀ m, m < n → ¬ (i < s.blowup_stage_index m)) ∧ n ≤ s.blowup_length :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm,
      Nat.find_le (by rw [s.blowup_stage_index_length]; exact hi)⟩
  cases n with
  | zero => exact absurd (s.center_eq_top_before_first hn1) h
  | succ m =>
      have hmi : s.blowup_stage_index m ≤ i := not_lt.mp (hn2 m (Nat.lt_succ_self m))
      refine ⟨m, by omega, ?_⟩
      rcases eq_or_lt_of_le hmi with heq | hlt
      · exact heq
      · exact absurd (s.center_top_between_stages hlt hn1) h

end BlowupSequence_1

namespace scheme_data_compatible

theorem compatible_blowup_step_1 {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (h : scheme_data_compatible φ t s) :
    compatible_blowup_sequences φ t.compatible_blowup_step s := by
  obtain ⟨hlen, σ, house_zero_2, exists_square_parameter_configuration, center_eq_comap_1⟩ := h
  have h_loc_21533 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.structure_morphism_to_spec i) (s.structure_morphism_to_spec i) φ :=
    tower_map_compatibility φ t s t.length σ house_zero_2 exists_square_parameter_configuration
  have h_loc_5353 : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t.length),
      IsPullback (σ b hb) (t.exists_prime_le_of_derivative_det_not_mem hab) (s.exists_prime_le_of_derivative_det_not_mem hab) (σ a (hab.trans hb)) :=
    tower_pullback_induction t s t.length σ exists_square_parameter_configuration
  obtain ⟨e, he1, intertwine_transformed_operator⟩ :
      ∃ e : ∀ i : ℕ, i ≤ t.compatible_blowup_step.length →
          (t.compatible_blowup_step.extend_by_product i ≅ Limits.pullback φ (s.structure_morphism_to_spec (t.blowup_stage_index i))),
        (∀ (i : ℕ) (hi : i ≤ t.compatible_blowup_step.length),
            (e i hi).hom ≫ Limits.pullback.fst φ (s.structure_morphism_to_spec (t.blowup_stage_index i))
              = t.structure_morphism_to_spec (t.blowup_stage_index i)) ∧
        (∀ (i : ℕ) (hi : i ≤ t.compatible_blowup_step.length),
            (e i hi).hom ≫ Limits.pullback.snd φ (s.structure_morphism_to_spec (t.blowup_stage_index i))
              = σ (t.blowup_stage_index i)
                  (t.stage_index_le_length (show i ≤ t.blowup_length from hi))) := by
    refine ⟨fun i hi => ((h_loc_21533 (t.blowup_stage_index i)
        (t.stage_index_le_length (show i ≤ t.blowup_length from hi))).flip).isoPullback, ?_, ?_⟩
    · intro i hi
      exact ((h_loc_21533 (t.blowup_stage_index i)
        (t.stage_index_le_length (show i ≤ t.blowup_length from hi))).flip).isoPullback_hom_fst
    · intro i hi
      exact ((h_loc_21533 (t.blowup_stage_index i)
        (t.stage_index_le_length (show i ≤ t.blowup_length from hi))).flip).isoPullback_hom_snd
  refine ⟨t.blowup_stage_index, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := t.blowup_stage_lt_length hi
    omega
  · intro i j _ hij
    exact t.strict_mono_blowup_stage_index hij
  · exact t.blowup_stage_index_length.trans hlen
  · intro i hi
    have hi' : i < t.length := by omega
    have hcomap : ((s.center i).comap (Limits.pullback.snd φ (s.structure_morphism_to_spec i))).comap
        (((h_loc_21533 i hi'.le).flip).isoPullback.hom) = t.center i := by
      rw [← Scheme.IdealSheafData.comap_comp,
        ((h_loc_21533 i hi'.le).flip).isoPullback_hom_snd]
      exact (center_eq_comap_1 i hi').symm
    rw [support_nonempty_iff_ne_top]
    constructor
    · intro eva_108
      refine t.exists_index_of_center_ne_top hi' ?_
      intro htop
      exact eva_108 ((comap_iso_eq_top_iff_1 _ _).mp (hcomap.trans htop))
    · rintro ⟨j, hj, rfl⟩
      intro htop
      refine t.blowup_center_ne_top hj ?_
      rw [← hcomap, htop]
      simp
  · intro i hi
    rw [he1 i hi, t.compressed_structure_morphism]
  · intro i hi hr
    have pri_105 : t.blowup_stage_index (i + 1) ≤ t.length :=
      t.stage_index_le_length (show i + 1 ≤ t.blowup_length from hi)
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, he1, s.pullback_first_projection_compatibility, he1, t.transition_map_eq_descent i]
      exact t.transition_comp_structure_morphism (t.blowup_stage_monotone (Nat.le_succ i))
    · rw [Category.assoc, Category.assoc, intertwine_transformed_operator, s.pullback_snd_descend, ← Category.assoc, intertwine_transformed_operator,
        t.transition_map_eq_descent i]
      exact (h_loc_5353 (t.blowup_stage_index i) (t.blowup_stage_index (i + 1))
        (t.blowup_stage_monotone (Nat.le_succ i)) pri_105).w.symm
  · intro i hi
    rw [intertwine_transformed_operator i hi.le]
    exact center_eq_comap_1 (t.blowup_stage_index i) (t.blowup_stage_lt_length hi)

end scheme_data_compatible

end SchemeGeometry_7
