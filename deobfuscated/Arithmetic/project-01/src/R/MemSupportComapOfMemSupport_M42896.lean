import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.PlaneInterpolationBound_M40628
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry_7

private theorem mem_support_comap_of_mem_support {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData)
    (x : ↥A) : x ∈ (I.comap f).support ↔ f.base x ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

private theorem pullback_support_nonempty_iff {W V Y T : Scheme.{u}} (u : V ⟶ Y) (c : W ⟶ V)
    [AlgebraicGeometry.Surjective c] (g : T ⟶ Y) (I : T.IdealSheafData) :
    (∃ x, x ∈ (I.comap (Limits.pullback.snd (c ≫ u) g)).support) ↔
      (∃ x, x ∈ (I.comap (Limits.pullback.snd u g)).support) := by
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ :
      ∃ q : Limits.pullback (c ≫ u) g ⟶ Limits.pullback u g,
        q ≫ Limits.pullback.fst u g = Limits.pullback.fst (c ≫ u) g ≫ c ∧
          q ≫ Limits.pullback.snd u g = Limits.pullback.snd (c ≫ u) g :=
    ⟨Limits.pullback.lift (Limits.pullback.fst (c ≫ u) g ≫ c)
        (Limits.pullback.snd (c ≫ u) g)
        (by rw [Category.assoc]; exact Limits.pullback.condition),
      Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _⟩
  have hA : IsPullback (Limits.pullback.fst (c ≫ u) g) q c (Limits.pullback.fst u g) := by
    refine IsPullback.of_bot ?_ tangent_size_one_of_height_axioms.symm (IsPullback.of_hasPullback u g)
    rw [rat_norm_inv_two_le_one]
    exact IsPullback.of_hasPullback (c ≫ u) g
  have hqs : AlgebraicGeometry.Surjective q := by
    rw [← hA.isoPullback_hom_snd]
    infer_instance
  have hbase : ∀ x : ↥(Limits.pullback (c ≫ u) g),
      (Limits.pullback.snd (c ≫ u) g).base x =
        (Limits.pullback.snd u g).base (q.base x) := by
    intro x
    rw [← rat_norm_inv_two_le_one]
    simp
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_support_comap_of_mem_support] at hx
    refine ⟨q.base x, ?_⟩
    rw [mem_support_comap_of_mem_support, ← hbase x]
    exact hx
  · rintro ⟨y, hy⟩
    rw [mem_support_comap_of_mem_support] at hy
    obtain ⟨x, hx⟩ := hqs.surj y
    refine ⟨x, ?_⟩
    rw [mem_support_comap_of_mem_support, hbase x, hx]
    exact hy

namespace compatible_blowup_sequences

theorem compatible_blowup_comp {W V Y : Scheme.{u}} {u : V ⟶ Y} {c : W ⟶ V}
    [AlgebraicGeometry.Surjective c]
    {s : BlowupSequence_1 Y} {s' : BlowupSequence_1 V} {t : BlowupSequence_1 W}
    (h : compatible_blowup_sequences u s' s) (hc : scheme_data_compatible c t s') :
    compatible_blowup_sequences (c ≫ u) t s := by
  unfold SchemeGeometry_7.compatible_blowup_sequences at h ⊢
  unfold SchemeGeometry_7.scheme_data_compatible at hc
  obtain ⟨r, e, hr1, rea_104, hlo_128, h_loc_20398, h_loc_21956, h_arg_1716, h_arg_573⟩ := h
  obtain ⟨hlen, σ, house_zero_2, exists_square_parameter_configuration, h_exists_50⟩ := hc
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s'.length := by
    intro i hi
    omega
  have hsq : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.structure_morphism_to_spec i) (s'.structure_morphism_to_spec i) c :=
    tower_map_compatibility c t s' t.length σ house_zero_2 exists_square_parameter_configuration
  have h_loc_19347 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (t.structure_morphism_to_spec i)
        (σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.structure_morphism_to_spec (r i)))
        (c ≫ u) (s.structure_morphism_to_spec (r i)) := by
    intro i hi
    have hcomm : s'.structure_morphism_to_spec i ≫ u =
        ((e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.structure_morphism_to_spec (r i))) ≫
          s.structure_morphism_to_spec (r i) := by
      rw [← h_loc_21956 i (hle i hi), Category.assoc, Category.assoc, Limits.pullback.condition]
    exact (hsq i hi).flip.paste_vert
      (IsPullback.of_iso_pullback ⟨hcomm⟩ (e i (hle i hi)) (h_loc_21956 i (hle i hi)) rfl)
  have h_loc_10171 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((h_loc_19347 i hi).isoPullback).hom ≫
          Limits.pullback.fst (c ≫ u) (s.structure_morphism_to_spec (r i)) = t.structure_morphism_to_spec i :=
    fun i hi => (h_loc_19347 i hi).isoPullback_hom_fst
  have h_loc_16861 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((h_loc_19347 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.structure_morphism_to_spec (r i)) =
        σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.structure_morphism_to_spec (r i)) :=
    fun i hi => (h_loc_19347 i hi).isoPullback_hom_snd
  have h_loc_21608 : ∀ (i : ℕ) (hi : i ≤ t.length) {Z : Scheme.{u}} (k : s.extend_by_product (r i) ⟶ Z),
      ((h_loc_19347 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.structure_morphism_to_spec (r i)) ≫ k =
        σ i hi ≫ (e i (hle i hi)).hom ≫
          Limits.pullback.snd u (s.structure_morphism_to_spec (r i)) ≫ k := by
    intro i hi Z k
    rw [← Category.assoc, h_loc_16861, Category.assoc, Category.assoc]
  have hc1 : ∀ i < t.length, r i < s.length := by
    intro i hi
    exact hr1 i (by omega)
  have nor_101 : ∀ (i j : ℕ), j ≤ t.length → i < j → r i < r j := by
    intro i j hj hij
    exact rea_104 i j (by omega) hij
  have hc3 : r t.length = s.length := by
    rw [hlen]
    exact hlo_128
  have hlo_110 : ∀ i < s.length,
      (∃ x, x ∈ ((s.center i).comap
        (Limits.pullback.snd (c ≫ u) (s.structure_morphism_to_spec i))).support) ↔
        ∃ j < t.length, r j = i := by
    intro i hi
    refine (pullback_support_nonempty_iff u c (s.structure_morphism_to_spec i) (s.center i)).trans ?_
    refine (h_loc_20398 i hi).trans ?_
    constructor
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
  have h_loc_21023 : ∀ (i : ℕ) (hi : i < t.length) (h_loc_5812 : r i ≤ r (i + 1)),
      t.transition_map i ≫ ((h_loc_19347 i (Nat.le_of_lt hi)).isoPullback).hom =
        ((h_loc_19347 (i + 1) hi).isoPullback).hom ≫ s.pullback_transition (c ≫ u) h_loc_5812 := by
    intro i hi h_loc_5812
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, BlowupSequence_1.pullback_first_projection_compatibility, h_loc_10171]
      rw [t.transition_map_eq_descend]
      exact t.transition_comp_structure_morphism _
    · simp only [Category.assoc, BlowupSequence_1.pullback_snd_descend, h_loc_16861, h_loc_21608]
      rw [← Category.assoc, ← (exists_square_parameter_configuration i hi).w, Category.assoc,
        ← Category.assoc (s'.transition_map i), h_arg_1716 i (by omega) h_loc_5812, Category.assoc,
        BlowupSequence_1.pullback_snd_descend]
  have h_le_6282 : ∀ (i : ℕ) (hi : i < t.length),
      t.center i = (s.center (r i)).comap
        (((h_loc_19347 i (Nat.le_of_lt hi)).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.structure_morphism_to_spec (r i))) := by
    intro i hi
    rw [h_exists_50 i hi, h_arg_573 i (by omega), h_loc_16861,
      ← Scheme.IdealSheafData.comap_comp]
  exact ⟨r, fun i hi => (h_loc_19347 i hi).isoPullback, hc1, nor_101, hc3, hlo_110, h_loc_10171, h_loc_21023, h_le_6282⟩

end compatible_blowup_sequences

end SchemeGeometry_7
