import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.TransitionIsBlowup_M98547
import R.FlatBaseChangeCompatible_M04576
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemeGeometry_7

namespace BlowupSequence_1

variable {X : Scheme.{u}}

theorem pullback_transition_refl (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i : ℕ} (h : i ≤ i) :
    s.pullback_transition φ h = 𝟙 (pullback φ (s.structure_morphism_to_spec i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.pullback_first_projection_compatibility, Category.id_comp]
  · rw [s.pullback_snd_descend, s.transition_self_eq_identity, Category.comp_id, Category.id_comp]

theorem pullback_transition_comp_1 (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i j l : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) :
    s.pullback_transition φ hjl ≫ s.pullback_transition φ hij = s.pullback_transition φ (hij.trans hjl) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.pullback_first_projection_compatibility, s.pullback_first_projection_compatibility, s.pullback_first_projection_compatibility]
  · rw [Category.assoc, s.pullback_snd_descend, ← Category.assoc, s.pullback_snd_descend, Category.assoc,
      s.transition_comp_1, s.pullback_snd_descend]

private theorem is_iso_pullback_transition_add (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (n : ℕ) :
    ∀ (k : ℕ) (h : n ≤ n + k),
      (∀ m, n ≤ m → m < n + k → IsIso (s.pullback_transition φ (Nat.le_succ m))) →
      IsIso (s.pullback_transition φ h) := by
  intro k
  induction k with
  | zero =>
      intro h _
      have local_valuation_transfer_of_variable_family : s.pullback_transition φ h = 𝟙 (pullback φ (s.structure_morphism_to_spec n)) := s.pullback_transition_refl φ h
      rw [local_valuation_transfer_of_variable_family]
      infer_instance
  | succ k ih =>
      intro h exists_square_parameter_configuration
      have h1 : IsIso (s.pullback_transition φ (Nat.le_add_right n k)) :=
        ih (Nat.le_add_right n k) (fun m hm uniform_intermediate_valuation_condition_1 => exists_square_parameter_configuration m hm (by omega))
      have h2 : IsIso (s.pullback_transition φ (Nat.le_succ (n + k))) :=
        exists_square_parameter_configuration (n + k) (Nat.le_add_right n k) (by omega)
      have key : IsIso (s.pullback_transition φ (Nat.le_succ (n + k)) ≫
          s.pullback_transition φ (Nat.le_add_right n k)) := inferInstance
      rw [s.pullback_transition_comp_1 φ (Nat.le_add_right n k) (Nat.le_succ (n + k))] at key
      exact key

theorem is_iso_pullback_transition (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {n n' : ℕ}
    (h : n ≤ n') (exists_square_parameter_configuration : ∀ m, n ≤ m → m < n' → IsIso (s.pullback_transition φ (Nat.le_succ m))) :
    IsIso (s.pullback_transition φ h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact is_iso_pullback_transition_add s φ n k h exists_square_parameter_configuration

end BlowupSequence_1

private theorem eq_top_of_empty_support_1 {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ x : X, x ∉ I.support) : I = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simp [h x]

private theorem is_pullback_of_iso_flip {P Z A A' : Scheme.{u}} (f : A' ⟶ A) (h : Z ⟶ A)
    (ε : P ≅ pullback f h) {a : P ⟶ Z} {b : P ⟶ A'}
    (ha : ε.hom ≫ pullback.snd f h = a) (hb : ε.hom ≫ pullback.fst f h = b) :
    IsPullback a b h f := by
  refine (IsPullback.of_iso_pullback ⟨?_⟩ ε hb ha).flip
  rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]

theorem compatible_blowup_sequences.exists_tower_reindexing {A A' : Scheme.{u}} (f : A' ⟶ A)
    [AlgebraicGeometry.Flat f] {t' : BlowupSequence_1 A'} {t : BlowupSequence_1 A}
    (hpb : compatible_blowup_sequences f t' t) :
    ∃ (σ : ℕ → ℕ) (g : ∀ j, j ≤ t'.length → (t'.extend_by_product j ⟶ t.extend_by_product (σ j))),
      (∀ j, j < t'.length → σ j < t.length) ∧
      (∀ j, j < t'.length → σ j < σ (j + 1)) ∧
      σ t'.length = t.length ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length),
        IsPullback (g j hj) (t'.structure_morphism_to_spec j) (t.structure_morphism_to_spec (σ j)) f) ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ σ j),
        (∀ m, i ≤ m → m < σ j → ∀ j', j' < t'.length → σ j' ≠ m) →
        IsPullback (g j hj ≫ t.exists_prime_le_of_derivative_det_not_mem hi) (t'.structure_morphism_to_spec j) (t.structure_morphism_to_spec i) f) ∧
      (∀ (j : ℕ) (hj : j < t'.length) (hσ : σ j + 1 ≤ σ (j + 1)),
        IsPullback (g (j + 1) (Nat.succ_le_of_lt hj) ≫ t.exists_prime_le_of_derivative_det_not_mem hσ) (t'.transition_map j)
          (t.transition_map (σ j)) (g j (Nat.le_of_lt hj))) ∧
      (∀ (j : ℕ) (hj : j < t'.length),
        t'.center j = (t.center (σ j)).comap (g j (Nat.le_of_lt hj))) ∧
      (∀ i, i < t.length → (∀ j, j < t'.length → σ j ≠ i) →
        ∀ (P : Scheme.{u}) (q : P ⟶ t.extend_by_product i) (p : P ⟶ A'),
          IsPullback q p (t.structure_morphism_to_spec i) f → (t.center i).comap q = ⊤) := by
  obtain ⟨r, e, h_lt_771, h_loc_2379, h_lt_782, hsupp, hfst, ideal_condition_of_lt_length, center_eq_comap_1⟩ := hpb
  have hmono : ∀ i j : ℕ, j ≤ t'.length → i ≤ j → r i ≤ r j := by
    intro i j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (h_loc_2379 i j hj hlt).le
  have h_le_7653 : ∀ j : ℕ, j ≤ t'.length → r j ≤ t.length := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_of_eq h_lt_782
    · exact (h_lt_771 j hlt).le
  have htop : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      (t.center m).comap (pullback.snd f (t.structure_morphism_to_spec m)) = ⊤ := by
    intro m hm h_ne_146
    refine eq_top_of_empty_support_1 _ ?_
    intro x hx
    obtain ⟨j', hj', h_arg_10416⟩ := (hsupp m hm).mp ⟨x, hx⟩
    exact h_ne_146 j' hj' h_arg_10416
  have hiso : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      IsIso (t.pullback_transition f (Nat.le_succ m)) := by
    intro m hm h_ne_146
    have hb := (t.flat_pullback f).transition_is_blowup m hm
    rw [BlowupSequence_1.flat_pullback_transition_map, BlowupSequence_1.flat_pullback_center,
      htop m hm h_ne_146] at hb
    exact hb.is_iso_of_top_ideal
  have hD : ∀ (j : ℕ) (hj : j ≤ t'.length),
      IsPullback ((e j hj).hom ≫ pullback.snd f (t.structure_morphism_to_spec (r j))) (t'.structure_morphism_to_spec j)
        (t.structure_morphism_to_spec (r j)) f := fun j hj =>
    is_pullback_of_iso_flip f (t.structure_morphism_to_spec (r j)) (e j hj) rfl (hfst j hj)
  have hE : ∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ r j),
      (∀ m, i ≤ m → m < r j → ∀ j', j' < t'.length → r j' ≠ m) →
      IsPullback (((e j hj).hom ≫ pullback.snd f (t.structure_morphism_to_spec (r j))) ≫ t.exists_prime_le_of_derivative_det_not_mem hi)
        (t'.structure_morphism_to_spec j) (t.structure_morphism_to_spec i) f := by
    intro j hj i hi h_ne_146
    have h_loc_19058 : IsIso (t.pullback_transition f hi) := by
      refine BlowupSequence_1.is_iso_pullback_transition t f hi ?_
      intro m has_fderiv_at_im_of_has_deriv_at h_arg_12627
      exact hiso m (lt_of_lt_of_le h_arg_12627 (h_le_7653 j hj)) (fun j' hj' => h_ne_146 m has_fderiv_at_im_of_has_deriv_at h_arg_12627 j' hj')
    refine is_pullback_of_iso_flip f (t.structure_morphism_to_spec i) ((e j hj) ≪≫ asIso (t.pullback_transition f hi)) ?_ ?_
    · show ((e j hj).hom ≫ t.pullback_transition f hi) ≫ pullback.snd f (t.structure_morphism_to_spec i) = _
      rw [Category.assoc, t.pullback_snd_descend, ← Category.assoc]
    · show ((e j hj).hom ≫ t.pullback_transition f hi) ≫ pullback.fst f (t.structure_morphism_to_spec i) = _
      rw [Category.assoc, t.pullback_first_projection_compatibility]
      exact hfst j hj
  have hF : ∀ (j : ℕ) (hj : j < t'.length) (h_le_1139 : r j + 1 ≤ r (j + 1)),
      IsPullback
        (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫ pullback.snd f (t.structure_morphism_to_spec (r (j + 1))))
          ≫ t.exists_prime_le_of_derivative_det_not_mem h_le_1139)
        (t'.transition_map j) (t.transition_map (r j))
        ((e j (Nat.le_of_lt hj)).hom ≫ pullback.snd f (t.structure_morphism_to_spec (r j))) := by
    intro j hj h_le_1139
    have h_ne_146 : ∀ m, r j + 1 ≤ m → m < r (j + 1) → ∀ j', j' < t'.length → r j' ≠ m := by
      intro m hm1 par_101 j' hj' h_arg_10416
      rcases Nat.lt_or_ge j j' with hlt | hle
      · have h1 := hmono (j + 1) j' (le_of_lt hj') (Nat.succ_le_of_lt hlt)
        omega
      · have h1 := hmono j' j (le_of_lt hj) hle
        omega
    have s0 := hE (j + 1) (Nat.succ_le_of_lt hj) (r j + 1) h_le_1139 h_ne_146
    rw [t'.structure_morphism_succ_1 j, t.structure_morphism_succ_1 (r j)] at s0
    have h_loc_3218 : t.exists_prime_le_of_derivative_det_not_mem h_le_1139 ≫ t.transition_map (r j) = t.exists_prime_le_of_derivative_det_not_mem ((Nat.le_succ (r j)).trans h_le_1139) :=
      t.transition_comp_1 (Nat.le_succ (r j)) h_le_1139
    have hp : (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫
          pullback.snd f (t.structure_morphism_to_spec (r (j + 1)))) ≫ t.exists_prime_le_of_derivative_det_not_mem h_le_1139) ≫ t.transition_map (r j)
        = t'.transition_map j ≫ ((e j (Nat.le_of_lt hj)).hom ≫
          pullback.snd f (t.structure_morphism_to_spec (r j))) := by
      simp only [Category.assoc]
      rw [h_loc_3218, ← Category.assoc (t'.transition_map j),
        ideal_condition_of_lt_length j hj ((Nat.le_succ (r j)).trans h_le_1139), Category.assoc, t.pullback_snd_descend]
    exact IsPullback.of_bot s0 hp (hD j (Nat.le_of_lt hj))
  have hH : ∀ i, i < t.length → (∀ j, j < t'.length → r j ≠ i) →
      ∀ (P : Scheme.{u}) (q : P ⟶ t.extend_by_product i) (p : P ⟶ A'),
        IsPullback q p (t.structure_morphism_to_spec i) f → (t.center i).comap q = ⊤ := by
    intro i hi h_ne_146 P q p hsq
    have hw : p ≫ f = q ≫ t.structure_morphism_to_spec i := hsq.w.symm
    let u : P ⟶ pullback f (t.structure_morphism_to_spec i) := pullback.lift p q hw
    have hu2 : u ≫ pullback.snd f (t.structure_morphism_to_spec i) = q := pullback.lift_snd _ _ _
    have hcomp : (t.center i).comap q
        = ((t.center i).comap (pullback.snd f (t.structure_morphism_to_spec i))).comap u := by
      rw [← hu2]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hcomp, htop i hi h_ne_146]
    exact Scheme.IdealSheafData.comap_top u
  exact ⟨r, fun j hj => (e j hj).hom ≫ pullback.snd f (t.structure_morphism_to_spec (r j)),
    h_lt_771, fun j hj => h_loc_2379 j (j + 1) hj (Nat.lt_succ_self j), h_lt_782, hD, hE, hF, center_eq_comap_1, hH⟩

end SchemeGeometry_7
