import Mathlib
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

namespace BlowupSequence_1

private theorem stage_index_le_of_center_equiv {X' X : Scheme.{u}} (t : BlowupSequence_1 X')
    (s : BlowupSequence_1 X) (hlen : t.length = s.length)
    (center_eq_comap_1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.stage_index a ≤ s.stage_index a := by
  refine t.stage_index_le_of_center (s.le_stage_index a) ?_
  rcases s.stage_center_ne_top_or_end a with hd | hd
  · by_cases hlt : s.stage_index a < s.length
    · exact Or.inl fun hc => hd ((center_eq_comap_1 _ hlt).mp hc)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem stage_index_eq_of_center_equiv {X' X : Scheme.{u}} (t : BlowupSequence_1 X') (s : BlowupSequence_1 X)
    (hlen : t.length = s.length)
    (center_eq_comap_1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.stage_index a = s.stage_index a :=
  le_antisymm (stage_index_le_of_center_equiv t s hlen center_eq_comap_1 a)
    (stage_index_le_of_center_equiv s t hlen.symm (fun i hi => (center_eq_comap_1 i (by omega)).symm) a)

theorem blowup_stage_index_apply_eq {X' X : Scheme.{u}} (t : BlowupSequence_1 X') (s : BlowupSequence_1 X)
    (hlen : t.length = s.length)
    (center_eq_comap_1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (j : ℕ) :
    t.blowup_stage_index j = s.blowup_stage_index j := by
  induction j with
  | zero =>
      rw [blowup_stage_index_zero, blowup_stage_index_zero]
      exact stage_index_eq_of_center_equiv t s hlen center_eq_comap_1 0
  | succ j ih =>
      rw [blowup_stage_index_succ, blowup_stage_index_succ, ih]
      exact stage_index_eq_of_center_equiv t s hlen center_eq_comap_1 _

private theorem blowup_length_le_of_center_equiv {X' X : Scheme.{u}} (t : BlowupSequence_1 X')
    (s : BlowupSequence_1 X) (hlen : t.length = s.length)
    (center_eq_comap_1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.blowup_length ≤ s.blowup_length := by
  by_contra hc
  push Not at hc
  have h1 : t.blowup_stage_index s.blowup_length < t.length := t.blowup_stage_lt_length hc
  have h2 : s.blowup_stage_index s.blowup_length = s.length := s.blowup_stage_index_length
  have h3 := blowup_stage_index_apply_eq t s hlen center_eq_comap_1 s.blowup_length
  omega

theorem blowup_length_eq_of_same_trivial_centers {X' X : Scheme.{u}} (t : BlowupSequence_1 X') (s : BlowupSequence_1 X)
    (hlen : t.length = s.length)
    (center_eq_comap_1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.blowup_length = s.blowup_length :=
  le_antisymm (blowup_length_le_of_center_equiv t s hlen center_eq_comap_1)
    (blowup_length_le_of_center_equiv s t hlen.symm (fun i hi => (center_eq_comap_1 i (by omega)).symm))

private theorem transition_eq_transport_of_index_eq {X : Scheme.{u}} (s : BlowupSequence_1 X) {a b : ℕ} (h : a ≤ b)
    (h' : a = b) : s.exists_prime_le_of_derivative_det_not_mem h = eqToHom (congrArg s.extend_by_product h'.symm) := by
  subst h'
  rw [s.tower_transition_self h, eqToHom_refl]

private theorem descended_map_cast {X : Scheme.{u}} (s : BlowupSequence_1 X) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    eqToHom (congrArg s.extend_by_product hb) ≫ s.exists_prime_le_of_derivative_det_not_mem h' = s.exists_prime_le_of_derivative_det_not_mem h ≫ eqToHom (congrArg s.extend_by_product ha) := by
  subst ha
  subst hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem transition_comp_structure_morphism_2 {X : Scheme.{u}} (s : BlowupSequence_1 X) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg s.extend_by_product h) ≫ s.structure_morphism_to_spec b = s.structure_morphism_to_spec a := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private theorem center_comap_eq_to_hom {X : Scheme.{u}} (s : BlowupSequence_1 X) {a b : ℕ} (h : a = b) :
    (s.center b).comap (eqToHom (congrArg s.extend_by_product h)) = s.center a := by
  subst h
  simp

theorem compatible_step_of_nontrivial_centers {X : Scheme.{u}} (t : BlowupSequence_1 X)
    (h : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) : t.compatible_blowup_step.isomorphic_blowup_sequences t := by
  have hnext : ∀ a : ℕ, t.stage_index a = a := by
    intro a
    refine le_antisymm (t.stage_index_le_of_center le_rfl ?_) (t.le_stage_index a)
    by_cases ha : a < t.length
    · exact Or.inl (h a ha)
    · exact Or.inr (by omega)
  have h_loc_15107 : ∀ j : ℕ, t.blowup_stage_index j = j := by
    intro j
    induction j with
    | zero => rw [t.blowup_stage_index_zero, hnext]
    | succ j ih => rw [t.blowup_stage_index_succ, hnext, ih]
  have h_loc_364 : t.compatible_blowup_step.length = t.length := by
    have h2 := t.blowup_stage_index_length
    rw [h_loc_15107] at h2
    exact h2
  have h1 : (eqToIso (congrArg t.extend_by_product (h_loc_15107 0))).hom ≫ t.isoZero.hom = t.compatible_blowup_step.isoZero.hom := by
    rw [t.compatible_step_iso_zero, t.initial_stage_iso_hom, t.structure_morphism_eq_descend,
      t.transition_eq_transport_of_index_eq _ (h_loc_15107 0).symm]
    rfl
  have h2 : ∀ i : ℕ, i < t.compatible_blowup_step.length →
      (eqToIso (congrArg t.extend_by_product (h_loc_15107 (i + 1)))).hom ≫ t.transition_map i
        = t.compatible_blowup_step.transition_map i ≫ (eqToIso (congrArg t.extend_by_product (h_loc_15107 i))).hom := by
    intro i _
    rw [t.transition_map_eq_descent, t.transition_map_eq_descend]
    exact t.descended_map_cast (h_loc_15107 i) (h_loc_15107 (i + 1)) _ _
  have h3 : ∀ i : ℕ, i < t.compatible_blowup_step.length →
      (t.center i).comap (eqToIso (congrArg t.extend_by_product (h_loc_15107 i))).hom = t.compatible_blowup_step.center i := by
    intro i _
    exact t.center_comap_eq_to_hom (h_loc_15107 i)
  unfold BlowupSequence_1.isomorphic_blowup_sequences
  exact ⟨h_loc_364, fun i _ => eqToIso (congrArg t.extend_by_product (h_loc_15107 i)), h1, h2, h3⟩

theorem double_blowup_step_compatible {X : Scheme.{u}} (t : BlowupSequence_1 X) :
    t.compatible_blowup_step.compatible_blowup_step.isomorphic_blowup_sequences t.compatible_blowup_step :=
  t.compatible_blowup_step.compatible_step_of_nontrivial_centers (fun _ hi => t.compressed_center_ne_top hi)

end BlowupSequence_1

private theorem is_pullback_of_transport {P Y X Z X' Z' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hX : X = X') (int_109 : Z = Z') {f' : X' ⟶ Z'}
    (hf : eqToHom hX ≫ f' = f ≫ eqToHom int_109) :
    IsPullback (fst ≫ eqToHom hX) snd f' (g ≫ eqToHom int_109) := by
  subst hX
  subst int_109
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf ⊢
  rw [hf]
  exact h

private theorem center_comap_congr_index {X' X : Scheme.{u}} (t : BlowupSequence_1 X')
    (s : BlowupSequence_1 X) {a b : ℕ} (hab : a = b) (f : t.extend_by_product a ⟶ s.extend_by_product a)
    (hf : t.center a = (s.center a).comap f) :
    t.center a = (s.center b).comap (f ≫ eqToHom (congrArg s.extend_by_product hab)) := by
  subst hab
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

theorem scheme_data_compatible.compatible_blowup_step {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (h : scheme_data_compatible g t s) :
    scheme_data_compatible g t.compatible_blowup_step s.compatible_blowup_step := by
  have hiff : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤) :=
    fun i hi => h.center_eq_top_iff_1 i hi
  have hlen : t.length = s.length := h.compatible_center_support
  have h_loc_15107 : ∀ j : ℕ, t.blowup_stage_index j = s.blowup_stage_index j := BlowupSequence_1.blowup_stage_index_apply_eq t s hlen hiff
  have h_loc_364 : t.blowup_length = s.blowup_length := BlowupSequence_1.blowup_length_eq_of_same_trivial_centers t s hlen hiff
  unfold scheme_data_compatible at h ⊢
  obtain ⟨-, σ, house_zero_2, exists_square_parameter_configuration, center_eq_comap_1⟩ := h
  have h_loc_4400 := tower_map_compatibility g t s t.length σ house_zero_2 exists_square_parameter_configuration
  have h_loc_3218 := tower_pullback_induction t s t.length σ exists_square_parameter_configuration
  have h1 : (σ (t.blowup_stage_index 0) (t.stage_index_le_length (Nat.zero_le _)) ≫
        eqToHom (congrArg s.extend_by_product (h_loc_15107 0))) ≫ s.compatible_blowup_step.isoZero.hom
      = t.compatible_blowup_step.isoZero.hom ≫ g := by
    rw [s.compatible_step_iso_zero, t.compatible_step_iso_zero, s.initial_stage_iso_hom, t.initial_stage_iso_hom,
      Category.assoc, BlowupSequence_1.transition_comp_structure_morphism_2 s (h_loc_15107 0)]
    exact (h_loc_4400 (t.blowup_stage_index 0) (t.stage_index_le_length (Nat.zero_le _))).w
  have h2 : ∀ j : ℕ, ∀ hj : j < t.compatible_blowup_step.length,
      IsPullback
        (σ (t.blowup_stage_index (j + 1)) (t.stage_index_le_length hj) ≫
          eqToHom (congrArg s.extend_by_product (h_loc_15107 (j + 1))))
        (t.compatible_blowup_step.transition_map j) (s.compatible_blowup_step.transition_map j)
        (σ (t.blowup_stage_index j) (t.stage_index_le_length (le_of_lt hj)) ≫
          eqToHom (congrArg s.extend_by_product (h_loc_15107 j))) := by
    intro j hj
    rw [t.transition_map_eq_descent, s.transition_map_eq_descent]
    exact is_pullback_of_transport
      (h_loc_3218 (t.blowup_stage_index j) (t.blowup_stage_index (j + 1)) (t.blowup_stage_monotone (Nat.le_succ j))
        (t.stage_index_le_length hj))
      (congrArg s.extend_by_product (h_loc_15107 (j + 1))) (congrArg s.extend_by_product (h_loc_15107 j))
      (BlowupSequence_1.descended_map_cast s (h_loc_15107 j) (h_loc_15107 (j + 1))
        (t.blowup_stage_monotone (Nat.le_succ j)) (s.blowup_stage_monotone (Nat.le_succ j)))
  have h3 : ∀ j : ℕ, ∀ hj : j < t.compatible_blowup_step.length,
      t.compatible_blowup_step.center j = (s.compatible_blowup_step.center j).comap
        (σ (t.blowup_stage_index j) (t.stage_index_le_length (le_of_lt hj)) ≫
          eqToHom (congrArg s.extend_by_product (h_loc_15107 j))) := by
    intro j hj
    exact center_comap_congr_index t s (h_loc_15107 j)
      (σ (t.blowup_stage_index j) (t.stage_index_le_length (le_of_lt hj)))
      (center_eq_comap_1 (t.blowup_stage_index j) (t.blowup_stage_lt_length hj))
  exact ⟨h_loc_364, fun j hj => σ (t.blowup_stage_index j) (t.stage_index_le_length hj) ≫
    eqToHom (congrArg s.extend_by_product (h_loc_15107 j)), h1, h2, h3⟩

private theorem scheme_data_compatible_id {X : Scheme.{u}} {B B' : BlowupSequence_1 X}
    (h : B.isomorphic_blowup_sequences B') : scheme_data_compatible (𝟙 X) B B' := by
  unfold BlowupSequence_1.isomorphic_blowup_sequences at h
  unfold scheme_data_compatible
  obtain ⟨hlen, e, house_zero_2, exists_square_parameter_configuration, center_eq_comap_1⟩ := h
  refine ⟨hlen, fun i hi => (e i hi).hom, ?_, ?_, ?_⟩
  · rw [Category.comp_id]
    exact house_zero_2
  · intro i hi
    exact IsPullback.of_horiz_isIso ⟨exists_square_parameter_configuration i hi⟩
  · intro i hi
    exact (center_eq_comap_1 i hi).symm

theorem BlowupSequence_1.isomorphic_blowup_sequences.compatible_blowup_step {X : Scheme.{u}} {t₁ t₂ : BlowupSequence_1 X}
    (h : t₁.isomorphic_blowup_sequences t₂) : t₁.compatible_blowup_step.isomorphic_blowup_sequences t₂.compatible_blowup_step :=
  ((scheme_data_compatible_id h).compatible_blowup_step).plane_interpolation_bound
    (scheme_data_compatible_id (BlowupSequence_1.blowup_sequence_compatible_refl t₂.compatible_blowup_step))

end SchemeGeometry_7
