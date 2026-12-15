import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.FlatBaseChangeCompatible_M04576
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry_7

private theorem strict_mono_surjective_interval (L L' : ℕ) (r : ℕ → ℕ)
    (h1 : ∀ i, i < L' → r i < L)
    (h2 : ∀ i j, j ≤ L' → i < j → r i < r j)
    (h3 : r L' = L)
    (hsurj : ∀ i, i < L → ∃ j, j < L' ∧ r j = i) :
    ∀ i, i ≤ L' → r i = i := by
  have hA : ∀ i, i ≤ L' → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have exists_square_parameter_configuration := h2 n (n + 1) hn (Nat.lt_succ_self n)
      have h_le_3601 := ih (Nat.le_of_succ_le hn)
      omega
  have key : ∀ i, (∀ j, j < i → j ≤ L' → r j ≤ j) → i ≤ L' → r i ≤ i := by
    intro i ih hi
    by_contra hcon
    have hlt : i < r i := by omega
    have hle : r i ≤ L := by
      rcases Nat.lt_or_ge i L' with hc | hc
      · exact le_of_lt (h1 i hc)
      · have h_loc_5482 : i = L' := le_antisymm hi hc
        subst h_loc_5482
        exact le_of_eq h3
    obtain ⟨j, h_loc_132, hrj⟩ := hsurj i (by omega)
    have h_le_535 : j ≤ r j := hA j (le_of_lt h_loc_132)
    rcases Nat.lt_or_ge j i with hji | hji
    · have hij := ih j hji (le_of_lt h_loc_132)
      omega
    · have h_loc_5482 : j = i := by omega
      subst h_loc_5482
      omega
  have hB' : ∀ n i, i ≤ n → i ≤ L' → r i ≤ i := by
    intro n
    induction n with
    | zero =>
      intro i hi h_loc_23611
      exact key i (fun j hj _ => by omega) h_loc_23611
    | succ n ih =>
      intro i hi h_loc_23611
      exact key i (fun j _ h_loc_132 => ih j (by omega) h_loc_132) h_loc_23611
  intro i hi
  exact le_antisymm (hB' i i le_rfl hi) (hA i hi)

private theorem pullback_transition_square {X X' : Scheme.{u}} (s : BlowupSequence_1 X)
    (φ : X' ⟶ X) (i j j' : ℕ) (hj : j = i) (hj' : j' = i + 1) (hjj' : j ≤ j')
    (hij : i ≤ j) (hij' : i + 1 ≤ j') :
    IsPullback (pullback.snd φ (s.structure_morphism_to_spec j') ≫ s.exists_prime_le_of_derivative_det_not_mem hij')
      (s.pullback_transition φ hjj') (s.transition_map i)
      (pullback.snd φ (s.structure_morphism_to_spec j) ≫ s.exists_prime_le_of_derivative_det_not_mem hij) := by
  subst hj
  subst hj'
  simp only [BlowupSequence_1.transition_self_eq_identity, Category.comp_id]
  exact s.pullback_transition_square_1 φ _

private theorem center_comap_descend {X W V : Scheme.{u}} (s : BlowupSequence_1 X) {i j : ℕ}
    (hij : i ≤ j) (hji : j = i) (f : W ⟶ V) (g : V ⟶ s.extend_by_product j) :
    (s.center j).comap (f ≫ g) = (s.center i).comap (f ≫ g ≫ s.exists_prime_le_of_derivative_det_not_mem hij) := by
  subst hji
  rw [BlowupSequence_1.transition_self_eq_identity, Category.comp_id]

private theorem support_nonempty_of_ne_top {Y : Scheme.{u}} (I : Y.IdealSheafData) (h : I ≠ ⊤) :
    ((I.support : Set ↥Y)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro he
  apply h
  have hbot : I.support = ⊥ := SetLike.ext' (by rw [he]; rfl)
  exact (Scheme.IdealSheafData.support_eq_bot_iff I).mp hbot

theorem tower_center_support_condition_1 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence_1 X)
    (eva_108 : ∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.extend_by_product i))).Nonempty)
    (h_mem_236 : ∀ i : ℕ, i < s.length → ∀ x ∈ ((s.center i).support : Set ↥(s.extend_by_product i)),
      (s.structure_morphism_to_spec i).base x ∈ Set.range (⇑φ.base)) :
    ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))).support :
        Set ↥(pullback φ (s.structure_morphism_to_spec i)))).Nonempty := by
  intro i hi
  obtain ⟨x, hx⟩ := eva_108 i hi
  obtain ⟨y, hy⟩ := h_mem_236 i hi x hx
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := φ) (g := s.structure_morphism_to_spec i) y x hy
  refine ⟨z, ?_⟩
  have hmem : (pullback.snd φ (s.structure_morphism_to_spec i)) z ∈ ((s.center i).support : Set ↥(s.extend_by_product i)) := by
    rw [hz2]; exact hx
  rw [Scheme.IdealSheafData.support_comap]
  exact hmem

theorem compatible_blowup_sequences.compatible_center_support {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence_1 X'}
    {s : BlowupSequence_1 X} (h : compatible_blowup_sequences φ s' s)
    (h_mem_822 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))).support :
        Set ↥(pullback φ (s.structure_morphism_to_spec i)))).Nonempty) :
    s'.length = s.length := by
  obtain ⟨r, _, h1, h2, h3, h4, _, _, _⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := h_mem_822 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have local_valuation_transfer_of_variable_family := strict_mono_surjective_interval s.length s'.length r h1 h2 h3 hsurj
  have hfin := local_valuation_transfer_of_variable_family s'.length le_rfl
  omega

theorem compatible_blowup_sequences.blowup_sequence_pullback_compatibility {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence_1 X'}
    {s : BlowupSequence_1 X} (h : compatible_blowup_sequences φ s' s)
    (h_mem_822 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))).support :
        Set ↥(pullback φ (s.structure_morphism_to_spec i)))).Nonempty) :
    scheme_data_compatible φ s' s := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, abv_100, h7⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := h_mem_822 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have local_valuation_transfer_of_variable_family : ∀ i, i ≤ s'.length → r i = i :=
    strict_mono_surjective_interval s.length s'.length r h1 h2 h3 hsurj
  have hlen : s'.length = s.length := by
    have hfin := local_valuation_transfer_of_variable_family s'.length le_rfl
    omega
  refine ⟨hlen, fun i hi => (e i hi).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (r i)) ≫
      s.exists_prime_le_of_derivative_det_not_mem (le_of_eq (local_valuation_transfer_of_variable_family i hi).symm), ?_, ?_, ?_⟩
  · have h0 := h5 0 (Nat.zero_le s'.length)
    simp only [Category.assoc]
    rw [← s.structure_morphism_zero, s.transition_comp_structure_morphism, ← pullback.condition,
      ← Category.assoc, h0, s'.structure_morphism_zero]
  · intro i hi
    have h_le_8743 : i ≤ s'.length := le_of_lt hi
    have hi1 : i + 1 ≤ s'.length := hi
    have h_le_7653 : r i ≤ r (i + 1) := le_of_lt (h2 i (i + 1) hi1 (Nat.lt_succ_self i))
    have card_self_prod_le : IsPullback (e (i + 1) hi).hom (s'.transition_map i) (s.pullback_transition φ h_le_7653)
        (e i h_le_8743).hom := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      exact (abv_100 i hi h_le_7653).symm
    have norm_sub_sq_le : IsPullback
        (pullback.snd φ (s.structure_morphism_to_spec (r (i + 1))) ≫ s.exists_prime_le_of_derivative_det_not_mem (le_of_eq (local_valuation_transfer_of_variable_family (i + 1) hi1).symm))
        (s.pullback_transition φ h_le_7653) (s.transition_map i)
        (pullback.snd φ (s.structure_morphism_to_spec (r i)) ≫ s.exists_prime_le_of_derivative_det_not_mem (le_of_eq (local_valuation_transfer_of_variable_family i h_le_8743).symm)) :=
      pullback_transition_square s φ i (r i) (r (i + 1)) (local_valuation_transfer_of_variable_family i h_le_8743) (local_valuation_transfer_of_variable_family (i + 1) hi1) h_le_7653
        (le_of_eq (local_valuation_transfer_of_variable_family i h_le_8743).symm) (le_of_eq (local_valuation_transfer_of_variable_family (i + 1) hi1).symm)
    exact card_self_prod_le.paste_horiz norm_sub_sq_le
  · intro i hi
    have h_le_8743 : i ≤ s'.length := le_of_lt hi
    rw [h7 i hi]
    exact center_comap_descend s (le_of_eq (local_valuation_transfer_of_variable_family i h_le_8743).symm) (local_valuation_transfer_of_variable_family i h_le_8743) (e i h_le_8743).hom
      (pullback.snd φ (s.structure_morphism_to_spec (r i)))

theorem compatible_blowup_sequences.length_eq_of_nontrivial_centers {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (h : compatible_blowup_sequences φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    s'.length = s.length := by
  refine h.compatible_center_support ?_
  refine tower_center_support_condition_1 φ s
    (fun i hi => support_nonempty_of_ne_top (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

theorem compatible_blowup_sequences.scheme_data_compatible_of_proper_centers {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (h : compatible_blowup_sequences φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    scheme_data_compatible φ s' s := by
  refine h.blowup_sequence_pullback_compatibility ?_
  refine tower_center_support_condition_1 φ s
    (fun i hi => support_nonempty_of_ne_top (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

end SchemeGeometry_7
