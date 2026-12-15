import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.CompatibleBlowupStep_M30114
import R.TransitionIsBlowup_M98547
import R.CompatibleBlowupStep_M84508
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.FiniteBlowupSequenceOfRelation_M95276
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemeGeometry_7

def is_blowup_sequence_compatible {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequence_1 X')
    (s : BlowupSequence_1 X) : Prop :=
  ∃ (r : ℕ → ℕ) (e : ∀ i, i ≤ s'.length → (s'.extend_by_product i ≅ pullback φ (s.structure_morphism_to_spec (r i)))),
    (∀ i < s'.length, r i < s.length) ∧
    (∀ i j : ℕ, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i < s.length, (¬ ∃ j < s'.length, r j = i) →
      ¬ ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))).support) ∧
    (∀ (i : ℕ) (hi : i ≤ s'.length),
      (e i hi).hom ≫ pullback.fst φ (s.structure_morphism_to_spec (r i)) = s'.structure_morphism_to_spec i) ∧
    (∀ (i : ℕ) (hi : i < s'.length) (hr : r i ≤ r (i + 1)),
      s'.transition_map i ≫ (e i (Nat.le_of_lt hi)).hom =
        (e (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ s.pullback_transition φ hr) ∧
    (∀ (i : ℕ) (hi : i < s'.length),
      s'.center i =
        (s.center (r i)).comap
          ((e i (Nat.le_of_lt hi)).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (r i))))

private theorem ne_top_iff_support_nonempty {X : Scheme.{u}} (I : X.IdealSheafData) :
    I ≠ ⊤ ↔ ∃ x, x ∈ I.support := by
  have hiff : I.support = ⊥ ↔ I = ⊤ := by simp
  constructor
  · intro eva_108
    by_contra hx
    refine eva_108 (hiff.mp (SetLike.ext fun y => ⟨fun hy => ?_, fun hy => (hy : False).elim⟩))
    exact absurd (⟨y, hy⟩ : ∃ x, x ∈ I.support) hx
  · rintro ⟨x, hx⟩ hI
    rw [hiff.mpr hI] at hx
    exact hx

private theorem comap_iso_ne_top {X Y : Scheme.{u}} (E : X ≅ Y) (J : Y.IdealSheafData)
    (h : J ≠ ⊤) : J.comap E.hom ≠ ⊤ := by
  intro hc
  apply h
  have blo_104 : J = (J.comap E.hom).comap E.inv := by
    rw [← Scheme.IdealSheafData.comap_comp, E.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [blo_104, hc, Scheme.IdealSheafData.comap_top]

private theorem comp_eq_of_right_eq {A B C : Scheme.{u}} (u : A ⟶ B) {f g : B ⟶ C} (hfg : f = g)
    {k : A ⟶ C} (hk : u ≫ g = k) : u ≫ f = k := by
  rw [hfg]
  exact hk

private theorem comp_assoc_of_comp_eq {A B C D : Scheme.{u}} {u : A ⟶ B} {v : B ⟶ C} {w : A ⟶ C}
    (h : u ≫ v = w) (k : C ⟶ D) : u ≫ v ≫ k = w ≫ k := by
  rw [← Category.assoc, h]

private theorem comap_congr_1 {A B : Scheme.{u}} {u v : A ⟶ B} (h : u = v) (I : B.IdealSheafData) :
    I.comap u = I.comap v := by
  rw [h]

private theorem ideal_comap_congr {A B : Scheme.{u}} (u : A ⟶ B) {I J : B.IdealSheafData}
    (h : I = J) : I.comap u = J.comap u := by
  rw [h]

private noncomputable def pullback_map_of_iso {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ⟶ pullback φ g :=
  pullback.lift (pullback.fst φ f) (pullback.snd φ f ≫ θ.hom)
    (by rw [Category.assoc, hθ]; exact pullback.condition)

private theorem pullback_iso_hom_fst {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    pullback_map_of_iso φ f g θ hθ ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback.lift_fst _ _ _

private theorem pullback_iso_hom_snd {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    pullback_map_of_iso φ f g θ hθ ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback.lift_snd _ _ _

private noncomputable def pullback_iso_right {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ≅ pullback φ g where
  hom := pullback_map_of_iso φ f g θ hθ
  inv := pullback_map_of_iso φ g f θ.symm (by rw [← hθ, Iso.symm_hom, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback_iso_hom_fst, pullback_iso_hom_fst, Category.id_comp]
    · rw [Category.assoc, pullback_iso_hom_snd, ← Category.assoc, pullback_iso_hom_snd, Category.assoc, Iso.symm_hom,
        θ.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback_iso_hom_fst, pullback_iso_hom_fst, Category.id_comp]
    · rw [Category.assoc, pullback_iso_hom_snd, ← Category.assoc, pullback_iso_hom_snd, Category.assoc, Iso.symm_hom,
        θ.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem pullback_iso_hom_fst_1 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (pullback_iso_right φ f g θ hθ).hom ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback_iso_hom_fst φ f g θ hθ

private theorem pullback_iso_hom_snd_1 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (pullback_iso_right φ f g θ hθ).hom ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback_iso_hom_snd φ f g θ hθ

private theorem exists_pullback_iso_over_base {X X' A Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (u : A ≅ pullback φ f) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    ∃ v : A ≅ pullback φ g,
      v.hom ≫ pullback.fst φ g = u.hom ≫ pullback.fst φ f ∧
      v.hom ≫ pullback.snd φ g = u.hom ≫ pullback.snd φ f ≫ θ.hom := by
  refine ⟨u ≪≫ pullback_iso_right φ f g θ hθ, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, pullback_iso_hom_fst_1]
  · rw [Iso.trans_hom, Category.assoc, pullback_iso_hom_snd_1]

private theorem pullback_ideal_ne_top_iff_of_iso {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X)
    (g : Z' ⟶ X) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) (I : Z.IdealSheafData)
    (J : Z'.IdealSheafData) (hIJ : J.comap θ.hom = I) :
    (I.comap (pullback.snd φ f) ≠ ⊤) ↔ (J.comap (pullback.snd φ g) ≠ ⊤) := by
  have hlo_102 : (J.comap (pullback.snd φ g)).comap (pullback_iso_right φ f g θ hθ).hom
      = I.comap (pullback.snd φ f) := by
    rw [← Scheme.IdealSheafData.comap_comp, pullback_iso_hom_snd_1, Scheme.IdealSheafData.comap_comp, hIJ]
  constructor
  · intro h hc
    apply h
    rw [← hlo_102, hc, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [← hlo_102]
    exact comap_iso_ne_top (pullback_iso_right φ f g θ hθ) _ h

private theorem center_pullback_nontrivial_iff {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence_1 X)
    (i : ℕ) :
    ((s.center (s.blowup_stage_index i)).comap (pullback.snd φ (s.structure_morphism_to_spec (s.blowup_stage_index i))) ≠ ⊤) ↔
      ((s.compatible_blowup_step.center i).comap (pullback.snd φ (s.compatible_blowup_step.structure_morphism_to_spec i)) ≠ ⊤) :=
  pullback_ideal_ne_top_iff_of_iso φ (s.structure_morphism_to_spec (s.blowup_stage_index i)) (s.compatible_blowup_step.structure_morphism_to_spec i) (Iso.refl _)
    ((Category.id_comp (s.compatible_blowup_step.structure_morphism_to_spec i)).trans (s.compatible_step_projection i))
    (s.center (s.blowup_stage_index i)) (s.compatible_blowup_step.center i) (Scheme.IdealSheafData.comap_id _)

private theorem stage_iso_comp_structure {X : Scheme.{u}} (s : BlowupSequence_1 X) {a b : ℕ} (hab : a = b) :
    (eqToIso (congrArg s.extend_by_product hab)).hom ≫ s.structure_morphism_to_spec b = s.structure_morphism_to_spec a := by
  subst hab
  simp

private theorem center_comap_stage_iso {X : Scheme.{u}} (s : BlowupSequence_1 X) {a b : ℕ} (hab : a = b) :
    (s.center b).comap (eqToIso (congrArg s.extend_by_product hab)).hom = s.center a := by
  subst hab
  simp

private theorem transition_stage_iso_naturality {X : Scheme.{u}} (s : BlowupSequence_1 X) {p q p' q' : ℕ}
    (hp : p = p') (hq : q = q') (hpq : p ≤ q) (hpq' : p' ≤ q') :
    s.exists_prime_le_of_derivative_det_not_mem hpq ≫ (eqToIso (congrArg s.extend_by_product hp)).hom
      = (eqToIso (congrArg s.extend_by_product hq)).hom ≫ s.exists_prime_le_of_derivative_det_not_mem hpq' := by
  subst hp
  subst hq
  simp

private theorem center_pullback_ne_top {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence_1 X)
    {a b : ℕ} (hab : a = b)
    (h : (s.center b).comap (pullback.snd φ (s.structure_morphism_to_spec b)) ≠ ⊤) :
    (s.center a).comap (pullback.snd φ (s.structure_morphism_to_spec a)) ≠ ⊤ := by
  subst hab
  exact h

private theorem pullback_transition_refl_2 {X X' : Scheme.{u}} (s : BlowupSequence_1 X) (φ : X' ⟶ X) {i : ℕ}
    (h : i ≤ i) : s.pullback_transition φ h = 𝟙 (pullback φ (s.structure_morphism_to_spec i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.pullback_first_projection_compatibility, Category.id_comp]
  · rw [s.pullback_snd_descend, s.tower_transition_self, Category.comp_id, Category.id_comp]

private theorem pullback_transition_comp {X X' : Scheme.{u}} (s : BlowupSequence_1 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    s.pullback_transition φ hbc ≫ s.pullback_transition φ hab = s.pullback_transition φ (hab.trans hbc) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.pullback_first_projection_compatibility, s.pullback_first_projection_compatibility, s.pullback_first_projection_compatibility]
  · rw [Category.assoc, s.pullback_snd_descend, ← Category.assoc, s.pullback_snd_descend, Category.assoc,
      s.transition_comp_1, s.pullback_snd_descend]

private theorem pullback_transition_comp_assoc {X X' : Scheme.{u}} (s : BlowupSequence_1 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {W : Scheme.{u}}
    (k : pullback φ (s.structure_morphism_to_spec a) ⟶ W) :
    s.pullback_transition φ hbc ≫ s.pullback_transition φ hab ≫ k
      = s.pullback_transition φ (hab.trans hbc) ≫ k := by
  rw [← Category.assoc, pullback_transition_comp]

private theorem pullback_transition_snd_assoc {X X' : Scheme.{u}} (s : BlowupSequence_1 X) (φ : X' ⟶ X)
    {i i' : ℕ} (h : i ≤ i') {W : Scheme.{u}} (k : s.extend_by_product i ⟶ W) :
    s.pullback_transition φ h ≫ pullback.snd φ (s.structure_morphism_to_spec i) ≫ k
      = pullback.snd φ (s.structure_morphism_to_spec i') ≫ s.exists_prime_le_of_derivative_det_not_mem h ≫ k := by
  rw [← Category.assoc, s.pullback_snd_descend, Category.assoc]

namespace is_blowup_sequence_compatible

theorem compatible_blowup_step_1 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence_1 X'}
    {s : BlowupSequence_1 X} (h : is_blowup_sequence_compatible φ s' s) :
    compatible_blowup_sequences φ s'.compatible_blowup_step s.compatible_blowup_step := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  have hle : ∀ j : ℕ, j ≤ s'.blowup_length → s'.blowup_stage_index j ≤ s'.length := fun j hj =>
    s'.stage_index_le_length hj
  have h_loc_2379 : ∀ i i' : ℕ, i ≤ i' → i' ≤ s'.length → r i ≤ r i' := by
    intro i i' hii hi'
    rcases eq_or_lt_of_le hii with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h2 i i' hi' hlt)
  have h_loc_3218 : ∀ (i i' : ℕ) (hii' : i ≤ i') (hi' : i' ≤ s'.length) {W : Scheme.{u}}
      (k : pullback φ (s.structure_morphism_to_spec (r i)) ⟶ W),
      s'.exists_prime_le_of_derivative_det_not_mem hii' ≫ (e i (hii'.trans hi')).hom ≫ k
        = (e i' hi').hom ≫ s.pullback_transition φ (h_loc_2379 i i' hii' hi') ≫ k := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base =>
      intro hi W k
      rw [s'.tower_transition_self, Category.id_comp, pullback_transition_refl_2, Category.id_comp]
    | succ m hm ih =>
      intro hi W k
      have hm' : m ≤ s'.length := le_trans (Nat.le_succ m) hi
      have h_lt_1267 : m < s'.length := lt_of_lt_of_le (Nat.lt_succ_self m) hi
      have h_le_3192 : r m ≤ r (m + 1) := h_loc_2379 m (m + 1) (Nat.le_succ m) hi
      have exists_square_parameter_configuration : s'.transition_map m ≫ (e m hm').hom
          = (e (m + 1) hi).hom ≫ s.pullback_transition φ h_le_3192 := abv_100 m h_lt_1267 h_le_3192
      have h_mem_1416 : s'.exists_prime_le_of_derivative_det_not_mem (hm.trans (Nat.le_succ m)) = s'.transition_map m ≫ s'.exists_prime_le_of_derivative_det_not_mem hm := by
        rw [s'.transition_map_eq_descend]
        exact (s'.transition_comp_1 hm (Nat.le_succ m)).symm
      rw [h_mem_1416, Category.assoc, ih hm' k, ← Category.assoc, exists_square_parameter_configuration, Category.assoc,
        pullback_transition_comp_assoc]
  have key : ∀ j : ℕ, ∃ k : ℕ, j ≤ s'.blowup_length → s.blowup_stage_index k = r (s'.blowup_stage_index j) := by
    intro j
    rcases lt_trichotomy j s'.blowup_length with hj | hj | hj
    · have ha : s'.blowup_stage_index j < s'.length := s'.blowup_stage_lt_length hj
      have hc : s'.center (s'.blowup_stage_index j) ≠ ⊤ := s'.blowup_center_ne_top hj
      have nor_101 : s.center (r (s'.blowup_stage_index j)) ≠ ⊤ := by
        intro hcc
        apply hc
        rw [h7 (s'.blowup_stage_index j) ha, hcc, Scheme.IdealSheafData.comap_top]
      obtain ⟨k, _, valuation_condition_of_analytic_hypotheses⟩ := s.exists_index_of_center_ne_top (h1 _ ha) nor_101
      exact ⟨k, fun _ => valuation_condition_of_analytic_hypotheses⟩
    · refine ⟨s.blowup_length, fun _ => ?_⟩
      rw [s.blowup_stage_index_length, hj, s'.blowup_stage_index_length, h3]
    · exact ⟨0, fun hle' => absurd hle' (not_le.mpr hj)⟩
  choose μ hμ using key
  have hθ : ∀ (j : ℕ) (hj : j ≤ s'.blowup_length),
      (eqToIso (congrArg s.extend_by_product (hμ j hj).symm)).hom ≫ s.compatible_blowup_step.structure_morphism_to_spec (μ j)
        = s.structure_morphism_to_spec (r (s'.blowup_stage_index j)) := by
    intro j hj
    exact comp_eq_of_right_eq ((eqToIso (congrArg s.extend_by_product (hμ j hj).symm)).hom)
      (s.compatible_step_projection (μ j)) (stage_iso_comp_structure s (hμ j hj).symm)
  have h_loc_4299 : ∀ (j : ℕ) (hj : j ≤ s'.blowup_length),
      ∃ v : s'.compatible_blowup_step.extend_by_product j ≅ pullback φ (s.compatible_blowup_step.structure_morphism_to_spec (μ j)),
        v.hom ≫ pullback.fst φ (s.compatible_blowup_step.structure_morphism_to_spec (μ j))
            = (e (s'.blowup_stage_index j) (hle j hj)).hom ≫
                pullback.fst φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j))) ∧
        v.hom ≫ pullback.snd φ (s.compatible_blowup_step.structure_morphism_to_spec (μ j))
            = (e (s'.blowup_stage_index j) (hle j hj)).hom ≫
                pullback.snd φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j))) ≫
                  (eqToIso (congrArg s.extend_by_product (hμ j hj).symm)).hom := by
    intro j hj
    exact exists_pullback_iso_over_base φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j))) (s.compatible_blowup_step.structure_morphism_to_spec (μ j))
      (e (s'.blowup_stage_index j) (hle j hj)) (eqToIso (congrArg s.extend_by_product (hμ j hj).symm)) (hθ j hj)
  choose E h_arg_4722 h_arg_3807 using h_loc_4299
  have h_loc_19148 : ∀ (j : ℕ) (hj : j ≤ s'.blowup_length),
      (E j hj).hom ≫ pullback.fst φ (s.compatible_blowup_step.structure_morphism_to_spec (μ j)) = s'.compatible_blowup_step.structure_morphism_to_spec j := by
    intro j hj
    exact ((h_arg_4722 j hj).trans (h5 (s'.blowup_stage_index j) (hle j hj))).trans
      (s'.compatible_step_projection j).symm
  unfold compatible_blowup_sequences
  refine ⟨μ, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hh := hμ j (le_of_lt hj)
    have hlt : s.blowup_stage_index (μ j) < s.blowup_stage_index s.blowup_length := by
      rw [hh, s.blowup_stage_index_length]
      exact h1 (s'.blowup_stage_index j) (s'.blowup_stage_lt_length hj)
    exact s.strict_mono_blowup_stage_index.lt_iff_lt.mp hlt
  · intro j k hk hjk
    have hj1 : j ≤ s'.blowup_length := le_of_lt (lt_of_lt_of_le hjk hk)
    have hlt : s.blowup_stage_index (μ j) < s.blowup_stage_index (μ k) := by
      rw [hμ j hj1, hμ k hk]
      exact h2 (s'.blowup_stage_index j) (s'.blowup_stage_index k) (hle k hk) (s'.strict_mono_blowup_stage_index hjk)
    exact s.strict_mono_blowup_stage_index.lt_iff_lt.mp hlt
  · have hh : s.blowup_stage_index (μ s'.blowup_length) = s.blowup_stage_index s.blowup_length := by
      rw [hμ s'.blowup_length le_rfl, s'.blowup_stage_index_length, h3, s.blowup_stage_index_length]
    exact s.strict_mono_blowup_stage_index.injective hh
  · intro i hi
    have hi' : i < s.blowup_length := hi
    have h_loc_23611 : s.blowup_stage_index i < s.length := s.blowup_stage_lt_length hi'
    constructor
    · intro hx
      have eva_108 : (s.center (s.blowup_stage_index i)).comap
          (pullback.snd φ (s.structure_morphism_to_spec (s.blowup_stage_index i))) ≠ ⊤ :=
        (center_pullback_nontrivial_iff φ s i).mpr ((ne_top_iff_support_nonempty _).mpr hx)
      obtain ⟨eventually_eq_of_equal_invariants, hj0, h_ne_zero_821⟩ : ∃ j < s'.length, r j = s.blowup_stage_index i := by
        by_contra hcon
        exact h4 (s.blowup_stage_index i) h_loc_23611 hcon ((ne_top_iff_support_nonempty _).mp eva_108)
      have hK : (s.center (r eventually_eq_of_equal_invariants)).comap (pullback.snd φ (s.structure_morphism_to_spec (r eventually_eq_of_equal_invariants))) ≠ ⊤ :=
        center_pullback_ne_top φ s h_ne_zero_821 eva_108
      have center_eq_comap_1 : s'.center eventually_eq_of_equal_invariants ≠ ⊤ := by
        rw [h7 eventually_eq_of_equal_invariants hj0, Scheme.IdealSheafData.comap_comp]
        exact comap_iso_ne_top (e eventually_eq_of_equal_invariants (le_of_lt hj0)) _ hK
      obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := s'.exists_index_of_center_ne_top hj0 center_eq_comap_1
      refine ⟨k, val_151, ?_⟩
      apply s.strict_mono_blowup_stage_index.injective
      rw [hμ k (le_of_lt val_151), valuation_condition_of_analytic_hypotheses]
      exact h_ne_zero_821
    · rintro ⟨j, hj, rfl⟩
      refine (ne_top_iff_support_nonempty _).mp ((center_pullback_nontrivial_iff φ s (μ j)).mp ?_)
      refine center_pullback_ne_top φ s (hμ j (le_of_lt hj)) ?_
      intro hcc
      refine s'.blowup_center_ne_top hj ?_
      rw [h7 (s'.blowup_stage_index j) (s'.blowup_stage_lt_length hj), Scheme.IdealSheafData.comap_comp, hcc,
        Scheme.IdealSheafData.comap_top]
  · exact fun i hi => h_loc_19148 i hi
  · intro j hj hr
    have hj1 : j ≤ s'.blowup_length := le_of_lt hj
    have hj2 : j + 1 ≤ s'.blowup_length := hj
    have h_le_5156 : s'.blowup_stage_index (j + 1) ≤ s'.length := hle (j + 1) hj2
    have exists_square_parameter_configuration : s'.blowup_stage_index j ≤ s'.blowup_stage_index (j + 1) := le_of_lt (s'.blowup_stage_index_lt_succ j)
    have h_loc_5812 : r (s'.blowup_stage_index j) ≤ r (s'.blowup_stage_index (j + 1)) :=
      h_loc_2379 (s'.blowup_stage_index j) (s'.blowup_stage_index (j + 1)) exists_square_parameter_configuration h_le_5156
    refine pullback.hom_ext ?_ ?_
    · have hL : (s'.compatible_blowup_step.transition_map j ≫ (E j hj1).hom)
          ≫ pullback.fst φ (s.compatible_blowup_step.structure_morphism_to_spec (μ j)) = s'.compatible_blowup_step.structure_morphism_to_spec (j + 1) := by
        rw [Category.assoc, h_loc_19148 j hj1]
        exact (s'.compatible_blowup_step.structure_morphism_succ_1 j).symm
      have hR : ((E (j + 1) hj2).hom ≫ s.compatible_blowup_step.pullback_transition φ hr)
          ≫ pullback.fst φ (s.compatible_blowup_step.structure_morphism_to_spec (μ j)) = s'.compatible_blowup_step.structure_morphism_to_spec (j + 1) := by
        rw [Category.assoc, BlowupSequence_1.pullback_first_projection_compatibility, h_loc_19148 (j + 1) hj2]
      exact hL.trans hR.symm
    · have hL := (Category.assoc (s'.compatible_blowup_step.transition_map j) (E j hj1).hom
            (pullback.snd φ (s.compatible_blowup_step.structure_morphism_to_spec (μ j)))).trans
          (((whisker_eq (s'.compatible_blowup_step.transition_map j) (h_arg_3807 j hj1)).trans
              (eq_whisker (s'.transition_map_eq_descent j) _)).trans
            ((h_loc_3218 (s'.blowup_stage_index j) (s'.blowup_stage_index (j + 1)) exists_square_parameter_configuration h_le_5156 _).trans
              ((whisker_eq _ (pullback_transition_snd_assoc s φ h_loc_5812 _)).trans
                (whisker_eq _ (whisker_eq _
                  (transition_stage_iso_naturality s (hμ j hj1).symm (hμ (j + 1) hj2).symm h_loc_5812
                    (s.blowup_stage_monotone hr)))))))
      have hR := (Category.assoc (E (j + 1) hj2).hom (s.compatible_blowup_step.pullback_transition φ hr)
            (pullback.snd φ (s.compatible_blowup_step.structure_morphism_to_spec (μ j)))).trans
          ((whisker_eq (E (j + 1) hj2).hom
              (BlowupSequence_1.pullback_snd_descend s.compatible_blowup_step φ hr)).trans
            ((comp_assoc_of_comp_eq (h_arg_3807 (j + 1) hj2) (s.compatible_blowup_step.exists_prime_le_of_derivative_det_not_mem hr)).trans
              ((Category.assoc _ _ _).trans
                ((whisker_eq _ (Category.assoc _ _ _)).trans
                  (whisker_eq _ (whisker_eq _
                    (whisker_eq _ (s.reindexed_transition_eq hr))))))))
      exact hL.trans hR.symm
  · intro j hj
    have hj1 : j ≤ s'.blowup_length := le_of_lt hj
    have haj : s'.blowup_stage_index j < s'.length := s'.blowup_stage_lt_length hj
    refine Eq.trans ?_ (comap_congr_1 (h_arg_3807 j hj1) (s.center (s.blowup_stage_index (μ j)))).symm
    have hA := (center_comap_stage_iso s (hμ j hj1).symm).symm
    have hB := ideal_comap_congr (pullback.snd φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j)))) hA
    have hC := ideal_comap_congr (e (s'.blowup_stage_index j) (hle j hj1)).hom hB
    have hD : (s.center (r (s'.blowup_stage_index j))).comap
          ((e (s'.blowup_stage_index j) (hle j hj1)).hom ≫
            pullback.snd φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j))))
        = ((s.center (r (s'.blowup_stage_index j))).comap
            (pullback.snd φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j))))).comap
              (e (s'.blowup_stage_index j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have double_block_equiv_1 : (s.center (s.blowup_stage_index (μ j))).comap
          ((e (s'.blowup_stage_index j) (hle j hj1)).hom ≫
            pullback.snd φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j))) ≫
              (eqToIso (congrArg s.extend_by_product (hμ j hj1).symm)).hom)
        = ((s.center (s.blowup_stage_index (μ j))).comap
            (pullback.snd φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j))) ≫
              (eqToIso (congrArg s.extend_by_product (hμ j hj1).symm)).hom)).comap
                (e (s'.blowup_stage_index j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have dimension_eq_1 : ((s.center (s.blowup_stage_index (μ j))).comap
          (pullback.snd φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j))) ≫
            (eqToIso (congrArg s.extend_by_product (hμ j hj1).symm)).hom)).comap
              (e (s'.blowup_stage_index j) (hle j hj1)).hom
        = (((s.center (s.blowup_stage_index (μ j))).comap
            (eqToIso (congrArg s.extend_by_product (hμ j hj1).symm)).hom).comap
              (pullback.snd φ (s.structure_morphism_to_spec (r (s'.blowup_stage_index j))))).comap
                (e (s'.blowup_stage_index j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    exact (((h7 (s'.blowup_stage_index j) haj).trans hD).trans hC).trans (double_block_equiv_1.trans dimension_eq_1).symm

end is_blowup_sequence_compatible

namespace compatible_blowup_sequences

theorem compatible_blowup_sequences_implies_compatible {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence_1 X'}
    {s : BlowupSequence_1 X} (h : compatible_blowup_sequences φ s' s) :
    is_blowup_sequence_compatible φ s' s := by
  unfold compatible_blowup_sequences at h
  obtain ⟨r, e, h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  unfold is_blowup_sequence_compatible
  refine ⟨r, e, h1, h2, h3, ?_, h5, abv_100, h7⟩
  intro i hi hno hex
  exact hno ((h4 i hi).mp hex)

end compatible_blowup_sequences

end SchemeGeometry_7
