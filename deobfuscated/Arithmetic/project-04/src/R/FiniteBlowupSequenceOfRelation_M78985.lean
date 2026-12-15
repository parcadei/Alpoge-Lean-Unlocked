import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.TransitionIsBlowup_M98547
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

private theorem tower_comparison_of_stage_iso {X' : Scheme.{u}} {s' s'' : BlowupSequence_1 X'}
    (ε : ∀ i : ℕ, i ≤ s'.length → (s'.extend_by_product i ≅ s''.extend_by_product i))
    (h0 : (ε 0 (Nat.zero_le _)).hom ≫ s''.isoZero.hom = s'.isoZero.hom)
    (hst : ∀ i : ℕ, ∀ hi : i < s'.length,
      (ε (i + 1) hi).hom ≫ s''.transition_map i = s'.transition_map i ≫ (ε i hi.le).hom) :
    ∀ i : ℕ, ∀ hi : i ≤ s'.length, (ε i hi).hom ≫ s''.structure_morphism_to_spec i = s'.structure_morphism_to_spec i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [s''.structure_morphism_zero, s'.structure_morphism_zero]
    exact h0
  | succ n ih =>
    intro hi
    rw [s''.structure_morphism_succ_1 n, s'.structure_morphism_succ_1 n, ← Category.assoc,
      hst n hi, Category.assoc, ih (Nat.le_of_succ_le hi)]

private def stage_pullback_iso {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence_1 X) {a b : ℕ}
    (h : a = b) :
    Limits.pullback φ (s.structure_morphism_to_spec a) ≅ Limits.pullback φ (s.structure_morphism_to_spec b) :=
  eqToIso (by rw [h])

private theorem pullback_transport_fst {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence_1 X)
    {a b : ℕ} (h : a = b) :
    (stage_pullback_iso φ s h).hom ≫ Limits.pullback.fst φ (s.structure_morphism_to_spec b)
      = Limits.pullback.fst φ (s.structure_morphism_to_spec a) := by
  subst h
  simp [stage_pullback_iso]

private theorem pullback_transport_transition {X X' : Scheme.{u}} (φ : X' ⟶ X)
    (s : BlowupSequence_1 X) {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b') :
    (stage_pullback_iso φ s hb).hom ≫ s.pullback_transition φ hab'
      = s.pullback_transition φ hab ≫ (stage_pullback_iso φ s ha).hom := by
  subst ha
  subst hb
  have hpr : hab = hab' := rfl
  subst hpr
  simp [stage_pullback_iso]

private theorem center_comap_transport {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSequence_1 X) {a b : ℕ}
    (h : a = b) {W : Scheme.{u}} (g : W ⟶ Limits.pullback φ (s.structure_morphism_to_spec a)) :
    (s.center b).comap (g ≫ (stage_pullback_iso φ s h).hom ≫ Limits.pullback.snd φ (s.structure_morphism_to_spec b))
      = (s.center a).comap (g ≫ Limits.pullback.snd φ (s.structure_morphism_to_spec a)) := by
  subst h
  simp [stage_pullback_iso]

private theorem increasing_enumeration_unique {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (rea_104 : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (tangent_size_one_of_height_axioms : ∀ i, i < m → q i < L)
    (rat_norm_inv_two_le_one : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (h_loc_20398 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    ∀ i, i < n → i < m → r i ≤ q i := by
  have main : ∀ k i : ℕ, i < k → i < n → i < m → r i ≤ q i := by
    intro k
    induction k with
    | zero => intro i hik; exact absurd hik (Nat.not_lt_zero i)
    | succ k ih =>
      intro i hik combine_arithmetic_bounds has_fderiv_at_im_of_has_deriv_at
      by_contra hcon
      push Not at hcon
      have h_loc_433 : q i < L := tangent_size_one_of_height_axioms i has_fderiv_at_im_of_has_deriv_at
      obtain ⟨j, hjn, hj⟩ := (h_loc_20398 (q i) h_loc_433).mp ((hq4 (q i) h_loc_433).mpr ⟨i, has_fderiv_at_im_of_has_deriv_at, rfl⟩)
      have hji : j < i := by
        by_contra hc
        push Not at hc
        rcases Nat.eq_or_lt_of_le hc with h' | h'
        · rw [← h'] at hj
          omega
        · have hlt := rea_104 i j hjn.le h'
          omega
      have h1 : r j ≤ q j := ih j (by omega) (by omega) (by omega)
      have h2 : q j < q i := rat_norm_inv_two_le_one j i has_fderiv_at_im_of_has_deriv_at.le hji
      omega
  intro i combine_arithmetic_bounds has_fderiv_at_im_of_has_deriv_at
  exact main (i + 1) i (Nat.lt_succ_self i) combine_arithmetic_bounds has_fderiv_at_im_of_has_deriv_at

private theorem strict_enum_range {n m L : ℕ} {r q : ℕ → ℕ} {P : ℕ → Prop}
    (hr1 : ∀ i, i < n → r i < L)
    (rea_104 : ∀ i j : ℕ, j ≤ n → i < j → r i < r j)
    (hrn : r n = L)
    (h_loc_20398 : ∀ i, i < L → (P i ↔ ∃ j, j < n ∧ r j = i))
    (tangent_size_one_of_height_axioms : ∀ i, i < m → q i < L)
    (rat_norm_inv_two_le_one : ∀ i j : ℕ, j ≤ m → i < j → q i < q j)
    (hqm : q m = L)
    (hq4 : ∀ i, i < L → (P i ↔ ∃ j, j < m ∧ q j = i)) :
    n = m ∧ ∀ i, i ≤ n → r i = q i := by
  have diagonal_exponent_le_add_one := increasing_enumeration_unique rea_104 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one h_loc_20398 hq4
  have term_le_of_neg_translate := increasing_enumeration_unique rat_norm_inv_two_le_one hr1 rea_104 hq4 h_loc_20398
  have heq : ∀ i, i < n → i < m → r i = q i := fun i h1 h2 =>
    le_antisymm (diagonal_exponent_le_add_one i h1 h2) (term_le_of_neg_translate i h2 h1)
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | h_arg_2366 | hgt
    · exfalso
      have module_condition_of_extension : q n < L := tangent_size_one_of_height_axioms n hlt
      obtain ⟨j, hjn, hj⟩ := (h_loc_20398 (q n) module_condition_of_extension).mp ((hq4 (q n) module_condition_of_extension).mpr ⟨n, hlt, rfl⟩)
      have ha : r j = q j := heq j hjn (hjn.trans hlt)
      have hb : q j < q n := rat_norm_inv_two_le_one j n hlt.le hjn
      omega
    · exact h_arg_2366
    · exfalso
      have hrm : r m < L := hr1 m hgt
      obtain ⟨j, hjm, hj⟩ := (hq4 (r m) hrm).mp ((h_loc_20398 (r m) hrm).mpr ⟨m, hgt, rfl⟩)
      have ha : r j = q j := heq j (hjm.trans hgt) hjm
      have hb : r j < r m := rea_104 j m hgt.le hjm
      omega
  refine ⟨hnm, ?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with h | h
  · rw [h, hrn, hnm, hqm]
  · exact heq i h (by omega)

namespace compatible_blowup_sequences

theorem finite_blowup_sequence_of_relation {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : BlowupSequence_1 X} {s' s'' : BlowupSequence_1 X'}
    (h : compatible_blowup_sequences φ s' s) (e : s'.isomorphic_blowup_sequences s'') : compatible_blowup_sequences φ s'' s := by
  obtain ⟨r, E, hr1, rea_104, hlo_128, h_loc_20398, hfst, h_arg_2677, center_eq_comap_1⟩ := h
  obtain ⟨hlen, ε, h0, hst, hc⟩ := e
  have nonvanishing_on_closed_ball_of_frequently : ∀ i : ℕ, i ≤ s''.length → i ≤ s'.length := fun i hi => le_of_le_of_eq hi hlen.symm
  have h_loc_19099 : ∀ i : ℕ, i < s''.length → i < s'.length := fun i hi => lt_of_lt_of_eq hi hlen.symm
  have hSM := tower_comparison_of_stage_iso ε h0 hst
  refine ⟨r, fun i hi => (ε i (nonvanishing_on_closed_ball_of_frequently i hi)).symm ≪≫ E i (nonvanishing_on_closed_ball_of_frequently i hi),
    fun i hi => hr1 i (h_loc_19099 i hi), fun i j hj hij => rea_104 i j (nonvanishing_on_closed_ball_of_frequently j hj) hij,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlen]; exact hlo_128
  · intro i hi
    rw [h_loc_20398 i hi, hlen]
  · intro i hi
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hfst i (nonvanishing_on_closed_ball_of_frequently i hi)]
    rw [← hSM i (nonvanishing_on_closed_ball_of_frequently i hi)]
    simp
  · intro i hi hr
    have h1 := h_arg_2677 i (h_loc_19099 i hi) hr
    have h2 := hst i (h_loc_19099 i hi)
    have key : s''.transition_map i ≫ (ε i (nonvanishing_on_closed_ball_of_frequently i hi.le)).inv
        = (ε (i + 1) (h_loc_19099 i hi)).inv ≫ s'.transition_map i := by
      rw [← Iso.cancel_iso_hom_left (ε (i + 1) (h_loc_19099 i hi)), ← Category.assoc, h2]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, key, Category.assoc, h1, Category.assoc]
  · intro i hi
    have h1 := center_eq_comap_1 i (h_loc_19099 i hi)
    have h2 := hc i (h_loc_19099 i hi)
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Scheme.IdealSheafData.comap_comp, ← h1, ← h2, ← Scheme.IdealSheafData.comap_comp,
      Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem option_equiv_marked_label {X X' : Scheme.{u}} {φ : X' ⟶ X} {s : BlowupSequence_1 X} {s' s'' : BlowupSequence_1 X'}
    (h : compatible_blowup_sequences φ s' s) (h' : compatible_blowup_sequences φ s'' s) : s'.isomorphic_blowup_sequences s'' := by
  obtain ⟨r, E, hr1, rea_104, hlo_128, h_loc_20398, hfst, h_arg_2677, center_eq_comap_1⟩ := h
  obtain ⟨q, G, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3, hq4, h_arg_14748, weight_proportional_or_successor, h_arg_10568⟩ := h'
  obtain ⟨hnm, szp_100⟩ := strict_enum_range hr1 rea_104 hlo_128 h_loc_20398 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hq3 hq4
  refine ⟨hnm, fun i hi => E i hi ≪≫ stage_pullback_iso φ s (szp_100 i hi) ≪≫
    (G i (le_of_le_of_eq hi hnm)).symm, ?_, ?_, ?_⟩
  · have hne_106 : (G 0 (le_of_le_of_eq (Nat.zero_le _) hnm)).inv ≫ s''.structure_morphism_to_spec 0
        = Limits.pullback.fst φ (s.structure_morphism_to_spec (q 0)) := by
      rw [← h_arg_14748 0 (le_of_le_of_eq (Nat.zero_le _) hnm)]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← s''.structure_morphism_zero, hne_106, pullback_transport_fst, hfst 0 (Nat.zero_le _),
      s'.structure_morphism_zero]
  · intro i hi
    have hr : r i ≤ r (i + 1) := (rea_104 i (i + 1) hi (Nat.lt_succ_self i)).le
    have hq' : q i ≤ q (i + 1) :=
      (rat_norm_inv_two_le_one i (i + 1) (le_of_le_of_eq hi hnm) (Nat.lt_succ_self i)).le
    have h1 := h_arg_2677 i hi hr
    have h2 := weight_proportional_or_successor i (lt_of_lt_of_eq hi hnm) hq'
    have h_loc_1853 : (G (i + 1) (le_of_le_of_eq hi hnm)).inv ≫ s''.transition_map i
        = s.pullback_transition φ hq' ≫ (G i (le_of_le_of_eq (Nat.le_of_succ_le hi) hnm)).inv := by
      rw [← Iso.cancel_iso_hom_left (G (i + 1) (le_of_le_of_eq hi hnm)), ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, ← Category.assoc, ← h2]
      simp
    have hL2 := pullback_transport_transition φ s (szp_100 i (Nat.le_of_succ_le hi))
      (szp_100 (i + 1) hi) hr hq'
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, h_loc_1853]
    rw [reassoc_of% h1, reassoc_of% hL2]
  · intro i hi
    have h1 := center_eq_comap_1 i hi
    have h2 := h_arg_10568 i (lt_of_lt_of_eq hi hnm)
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [h2, h1, ← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact center_comap_transport φ s (szp_100 i (Nat.le_of_succ_le hi)) _

end compatible_blowup_sequences

end SchemeGeometry_7
