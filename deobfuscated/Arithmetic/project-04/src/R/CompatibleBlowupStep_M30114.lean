import Mathlib
import R.LiftUnique_M92452
import R.TransitionIsBlowup_M98547
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace SchemeGeometry_7

namespace BlowupSequence_1

variable {X : Scheme.{u}}

private theorem is_iso_descend_refl (s : BlowupSequence_1 X) {i : ℕ} (h : i ≤ i) :
    IsIso (s.exists_prime_le_of_derivative_det_not_mem h) := by
  have he : (homOfLE h : i ⟶ i).op = 𝟙 (Opposite.op i) := rfl
  have local_valuation_transfer_of_variable_family : s.exists_prime_le_of_derivative_det_not_mem h = 𝟙 (s.extend_by_product i) := by
    rw [BlowupSequence_1.descend_eq_tower_map, he]
    exact s.tower_1.map_id (Opposite.op i)
  rw [local_valuation_transfer_of_variable_family]
  infer_instance

theorem transition_iso_of_trivial_centers (s : BlowupSequence_1 X) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ s.length) (h : ∀ i, a ≤ i → i < b → s.center i = ⊤) :
    IsIso (s.exists_prime_le_of_derivative_det_not_mem hab) := by
  revert hb h
  induction b, hab using Nat.le_induction with
  | base =>
    intro _ _
    exact is_iso_descend_refl s _
  | succ b hab ih =>
    intro hb h
    have hbl : b ≤ s.length := le_trans (Nat.le_succ b) hb
    have hlt : b < s.length := lt_of_lt_of_le (Nat.lt_succ_self b) hb
    have center_eq_comap_1 : s.center b = ⊤ := h b hab (Nat.lt_succ_self b)
    have : IsIso (s.exists_prime_le_of_derivative_det_not_mem hab) :=
      ih hbl fun i hi hib => h i hi (Nat.lt_succ_of_lt hib)
    have hB : ideal_morphism_condition (s.transition_map b) (s.center b) := s.transition_is_blowup b hlt
    rw [center_eq_comap_1] at hB
    have : IsIso (s.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ b)) := by
      have h4 := hB.is_iso_of_top_ideal
      rw [s.transition_map_eq_descend b] at h4
      exact h4
    have h3 : IsIso (s.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ b) ≫ s.exists_prime_le_of_derivative_det_not_mem hab) := inferInstance
    rw [s.transition_comp_1 hab (Nat.le_succ b)] at h3
    exact h3

theorem exists_nontrivial_stage_or_end (s : BlowupSequence_1 X) (a : ℕ) :
    ∃ i, a ≤ i ∧ (s.center i ≠ ⊤ ∨ s.length ≤ i) :=
  ⟨max a s.length, le_max_left _ _, Or.inr (le_max_right _ _)⟩

noncomputable def stage_index (s : BlowupSequence_1 X) (a : ℕ) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) (s.exists_nontrivial_stage_or_end a)

theorem stage_index_spec (s : BlowupSequence_1 X) (a : ℕ) :
    a ≤ s.stage_index a ∧ (s.center (s.stage_index a) ≠ ⊤ ∨ s.length ≤ s.stage_index a) :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) (s.exists_nontrivial_stage_or_end a)

theorem le_stage_index (s : BlowupSequence_1 X) (a : ℕ) : a ≤ s.stage_index a :=
  (s.stage_index_spec a).1

theorem stage_center_ne_top_or_end (s : BlowupSequence_1 X) (a : ℕ) :
    s.center (s.stage_index a) ≠ ⊤ ∨ s.length ≤ s.stage_index a :=
  (s.stage_index_spec a).2

theorem stage_index_le_of_center (s : BlowupSequence_1 X) {a i : ℕ} (hi : a ≤ i)
    (h : s.center i ≠ ⊤ ∨ s.length ≤ i) : s.stage_index a ≤ i :=
  @Nat.find_min' _ (fun _ => Classical.propDecidable _) (s.exists_nontrivial_stage_or_end a) i ⟨hi, h⟩

theorem stage_index_le_length_1 (s : BlowupSequence_1 X) {a : ℕ} (h : a ≤ s.length) :
    s.stage_index a ≤ s.length :=
  s.stage_index_le_of_center h (Or.inr le_rfl)

theorem center_eq_top_before_stage (s : BlowupSequence_1 X) {a i : ℕ} (hai : a ≤ i)
    (h : i < s.stage_index a) : s.center i = ⊤ := by
  by_contra hc
  exact absurd (s.stage_index_le_of_center hai (Or.inl hc)) (not_le.mpr h)

noncomputable def blowup_stage_index (s : BlowupSequence_1 X) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (s.stage_index 0) (fun _ ih => s.stage_index (ih + 1)) j

@[simp] theorem blowup_stage_index_zero (s : BlowupSequence_1 X) : s.blowup_stage_index 0 = s.stage_index 0 := rfl

@[simp] theorem blowup_stage_index_succ (s : BlowupSequence_1 X) (j : ℕ) :
    s.blowup_stage_index (j + 1) = s.stage_index (s.blowup_stage_index j + 1) := rfl

theorem blowup_stage_index_lt_succ (s : BlowupSequence_1 X) (j : ℕ) : s.blowup_stage_index j < s.blowup_stage_index (j + 1) := by
  have h := s.le_stage_index (s.blowup_stage_index j + 1)
  rw [blowup_stage_index_succ]
  exact h

theorem blowup_stage_index_strict_mono (s : BlowupSequence_1 X) (j : ℕ) :
    s.blowup_stage_index j + 1 ≤ s.blowup_stage_index (j + 1) :=
  s.blowup_stage_index_lt_succ j

theorem strict_mono_blowup_stage_index (s : BlowupSequence_1 X) : StrictMono s.blowup_stage_index :=
  strictMono_nat_of_lt_succ s.blowup_stage_index_lt_succ

theorem blowup_stage_monotone (s : BlowupSequence_1 X) : Monotone s.blowup_stage_index :=
  s.strict_mono_blowup_stage_index.monotone

theorem le_blowup_stage_index (s : BlowupSequence_1 X) (j : ℕ) : j ≤ s.blowup_stage_index j :=
  s.strict_mono_blowup_stage_index.le_apply

theorem center_ne_top_or_length_le (s : BlowupSequence_1 X) (j : ℕ) :
    s.center (s.blowup_stage_index j) ≠ ⊤ ∨ s.length ≤ s.blowup_stage_index j := by
  cases j with
  | zero => exact s.stage_center_ne_top_or_end 0
  | succ j => exact s.stage_center_ne_top_or_end (s.blowup_stage_index j + 1)

theorem center_eq_top_before_first (s : BlowupSequence_1 X) {i : ℕ} (h : i < s.blowup_stage_index 0) :
    s.center i = ⊤ :=
  s.center_eq_top_before_stage (Nat.zero_le i) h

theorem center_top_between_stages (s : BlowupSequence_1 X) {i j : ℕ} (h1 : s.blowup_stage_index j < i)
    (h2 : i < s.blowup_stage_index (j + 1)) : s.center i = ⊤ :=
  s.center_eq_top_before_stage h1 h2

theorem exists_stage_index_ge_length (s : BlowupSequence_1 X) : ∃ j, s.length ≤ s.blowup_stage_index j :=
  ⟨s.length, s.le_blowup_stage_index s.length⟩

noncomputable def blowup_length (s : BlowupSequence_1 X) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) s.exists_stage_index_ge_length

theorem length_le_final_stage (s : BlowupSequence_1 X) :
    s.length ≤ s.blowup_stage_index s.blowup_length :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) s.exists_stage_index_ge_length

private theorem blowup_stage_index_le_length (s : BlowupSequence_1 X) (j : ℕ)
    (h : ∀ i, i < j → s.blowup_stage_index i < s.length) : s.blowup_stage_index j ≤ s.length := by
  cases j with
  | zero =>
      show s.stage_index 0 ≤ s.length
      exact s.stage_index_le_length_1 (Nat.zero_le _)
  | succ j =>
      have hj : s.blowup_stage_index j < s.length := h j (Nat.lt_succ_self j)
      show s.stage_index (s.blowup_stage_index j + 1) ≤ s.length
      exact s.stage_index_le_length_1 hj

theorem blowup_stage_index_length (s : BlowupSequence_1 X) : s.blowup_stage_index s.blowup_length = s.length := by
  refine le_antisymm (blowup_stage_index_le_length s s.blowup_length ?_)
    s.length_le_final_stage
  intro i hi
  have stable_subspace_of_commuting_span := @Nat.find_min _ (fun _ => Classical.propDecidable _)
    s.exists_stage_index_ge_length i hi
  exact not_le.mp stable_subspace_of_commuting_span

theorem blowup_stage_lt_length (s : BlowupSequence_1 X) {j : ℕ} (h : j < s.blowup_length) :
    s.blowup_stage_index j < s.length := by
  have h' : ¬ (s.length ≤ s.blowup_stage_index j) :=
    @Nat.find_min _ (fun _ => Classical.propDecidable _) s.exists_stage_index_ge_length j h
  exact not_le.mp h'

theorem stage_index_le_length (s : BlowupSequence_1 X) {j : ℕ} (h : j ≤ s.blowup_length) :
    s.blowup_stage_index j ≤ s.length := by
  cases j with
  | zero => exact s.stage_index_le_length_1 (Nat.zero_le _)
  | succ i =>
    have hi : i < s.blowup_length := lt_of_lt_of_le (Nat.lt_succ_self i) h
    have hlt : s.blowup_stage_index i + 1 ≤ s.length := s.blowup_stage_lt_length hi
    exact s.stage_index_le_length_1 hlt

theorem blowup_center_ne_top (s : BlowupSequence_1 X) {j : ℕ} (h : j < s.blowup_length) :
    s.center (s.blowup_stage_index j) ≠ ⊤ := by
  rcases s.center_ne_top_or_length_le j with hc | hc
  · exact hc
  · exact absurd hc (not_le.mpr (s.blowup_stage_lt_length h))

theorem is_iso_descend_first_stage (s : BlowupSequence_1 X) :
    IsIso (s.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le (s.blowup_stage_index 0))) := by
  refine s.transition_iso_of_trivial_centers (Nat.zero_le (s.blowup_stage_index 0)) ?_ ?_
  · exact s.stage_index_le_length_1 (Nat.zero_le _)
  · intro i _ hi
    exact s.center_eq_top_before_first hi

theorem is_iso_descend_between_stages (s : BlowupSequence_1 X) {j : ℕ} (h : j < s.blowup_length) :
    IsIso (s.exists_prime_le_of_derivative_det_not_mem (s.blowup_stage_index_strict_mono j)) := by
  refine s.transition_iso_of_trivial_centers (s.blowup_stage_index_strict_mono j)
    (s.stage_index_le_length (Nat.succ_le_of_lt h)) ?_
  intro i hi hib
  exact s.center_top_between_stages (Nat.lt_of_succ_le hi) hib

noncomputable def initial_compressed_stage_iso (s : BlowupSequence_1 X) : s.extend_by_product (s.blowup_stage_index 0) ≅ X :=
  haveI : IsIso (s.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le (s.blowup_stage_index 0))) := s.is_iso_descend_first_stage
  (asIso (s.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le (s.blowup_stage_index 0)))).trans s.isoZero

theorem initial_stage_iso_hom (s : BlowupSequence_1 X) :
    s.initial_compressed_stage_iso.hom = s.structure_morphism_to_spec (s.blowup_stage_index 0) := by
  rw [structure_morphism_eq_descend]
  rfl

noncomputable def compressed_blowup_tower (s : BlowupSequence_1 X) : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Monotone.functor s.blowup_stage_monotone).op ⋙ s.tower_1

private theorem selected_stage_center (s : BlowupSequence_1 X) (i : ℕ) (hi : i < s.blowup_length) :
    ideal_morphism_condition (s.compressed_blowup_tower.map (homOfLE (Nat.le_succ i)).op) (s.center (s.blowup_stage_index i)) := by
  have : IsIso (s.exists_prime_le_of_derivative_det_not_mem (s.blowup_stage_index_strict_mono i)) := s.is_iso_descend_between_stages hi
  have hB : ideal_morphism_condition (s.transition_map (s.blowup_stage_index i)) (s.center (s.blowup_stage_index i)) :=
    s.transition_is_blowup (s.blowup_stage_index i) (s.blowup_stage_lt_length hi)
  have hcomp := hB.blowup_compatible_of_iso (asIso (s.exists_prime_le_of_derivative_det_not_mem (s.blowup_stage_index_strict_mono i)))
  have heq : (asIso (s.exists_prime_le_of_derivative_det_not_mem (s.blowup_stage_index_strict_mono i))).hom ≫ s.transition_map (s.blowup_stage_index i)
      = s.exists_prime_le_of_derivative_det_not_mem (s.blowup_stage_monotone (Nat.le_succ i)) := by
    rw [BlowupSequence_1.transition_map_eq_descend]
    exact s.transition_comp_1 (Nat.le_succ (s.blowup_stage_index i)) (s.blowup_stage_index_strict_mono i)
  rw [heq] at hcomp
  show ideal_morphism_condition (s.exists_prime_le_of_derivative_det_not_mem (s.blowup_stage_monotone (Nat.le_succ i))) (s.center (s.blowup_stage_index i))
  exact hcomp

noncomputable def compatible_blowup_step (s : BlowupSequence_1 X) : BlowupSequence_1 X where
  length := s.blowup_length
  tower_1 := s.compressed_blowup_tower
  isoZero := s.initial_compressed_stage_iso
  center := fun j => s.center (s.blowup_stage_index j)
  boundary_lt_eq := s.selected_stage_center

@[simp] theorem compressed_length (s : BlowupSequence_1 X) : s.compatible_blowup_step.length = s.blowup_length := rfl

@[simp] theorem compatible_step_stage (s : BlowupSequence_1 X) (j : ℕ) :
    s.compatible_blowup_step.extend_by_product j = s.extend_by_product (s.blowup_stage_index j) := rfl

@[simp] theorem compressed_center_eq (s : BlowupSequence_1 X) (j : ℕ) :
    s.compatible_blowup_step.center j = s.center (s.blowup_stage_index j) := rfl

theorem compatible_step_iso_zero (s : BlowupSequence_1 X) : s.compatible_blowup_step.isoZero = s.initial_compressed_stage_iso := rfl

theorem reindexed_transition_eq (s : BlowupSequence_1 X) {j j' : ℕ} (h : j ≤ j') :
    s.compatible_blowup_step.exists_prime_le_of_derivative_det_not_mem h = s.exists_prime_le_of_derivative_det_not_mem (s.blowup_stage_monotone h) := by
  rw [BlowupSequence_1.descend_eq_tower_map, BlowupSequence_1.descend_eq_tower_map]
  rfl

theorem transition_map_eq_descent (s : BlowupSequence_1 X) (j : ℕ) :
    s.compatible_blowup_step.transition_map j = s.exists_prime_le_of_derivative_det_not_mem (s.blowup_stage_monotone (Nat.le_succ j)) := by
  rw [BlowupSequence_1.transition_map_eq_descend, reindexed_transition_eq]

theorem compressed_center_ne_top (s : BlowupSequence_1 X) {j : ℕ} (h : j < s.compatible_blowup_step.length) :
    s.compatible_blowup_step.center j ≠ ⊤ := by
  exact s.blowup_center_ne_top h

theorem compressed_top_eq (s : BlowupSequence_1 X) : s.compatible_blowup_step.top = s.top :=
  congrArg s.extend_by_product s.blowup_stage_index_length

private theorem structure_morphism_congr (s : BlowupSequence_1 X) {a b : ℕ} (h : a = b) :
    s.structure_morphism_to_spec a = eqToHom (congrArg s.extend_by_product h) ≫ s.structure_morphism_to_spec b := by
  subst h
  simp

theorem compatible_step_projection (s : BlowupSequence_1 X) (j : ℕ) :
    s.compatible_blowup_step.structure_morphism_to_spec j = s.structure_morphism_to_spec (s.blowup_stage_index j) := by
  have h0 : s.compatible_blowup_step.isoZero.hom = s.structure_morphism_to_spec (s.blowup_stage_index 0) := s.initial_stage_iso_hom
  rw [structure_morphism_eq_descend, reindexed_transition_eq, h0]
  exact s.transition_comp_structure_morphism _

theorem compressed_terminal_map (s : BlowupSequence_1 X) :
    s.compatible_blowup_step.terminal_tower_map = eqToHom s.compressed_top_eq ≫ s.terminal_tower_map := by
  have h0 : s.compatible_blowup_step.isoZero.hom = s.structure_morphism_to_spec (s.blowup_stage_index 0) := s.initial_stage_iso_hom
  have h1 : s.compatible_blowup_step.terminal_tower_map = s.structure_morphism_to_spec (s.blowup_stage_index s.compatible_blowup_step.length) := by
    rw [terminal_tower_map_eq_structure_morphism, structure_morphism_eq_descend, reindexed_transition_eq, h0]
    exact s.transition_comp_structure_morphism _
  rw [h1, terminal_tower_map_eq_structure_morphism]
  exact structure_morphism_congr s s.blowup_stage_index_length

theorem compatible_step_terminal_map (s : BlowupSequence_1 X) :
    s.compatible_blowup_step.terminal_tower_map = s.structure_morphism_to_spec (s.blowup_stage_index s.blowup_length) := by
  rw [terminal_tower_map_eq_structure_morphism]
  exact s.compatible_step_projection _

theorem compatible_step_terminal_transport (s : BlowupSequence_1 X) :
    eqToHom s.compressed_top_eq.symm ≫ s.compatible_blowup_step.terminal_tower_map = s.terminal_tower_map := by
  rw [compressed_terminal_map, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem compressed_sequence_condition (s : BlowupSequence_1 X) {S : Set X} (h : s.blowup_over_subset S) :
    s.compatible_blowup_step.blowup_over_subset S := by
  intro j hj x hx
  have hx' : x ∈ (s.center (s.blowup_stage_index j)).support := hx
  have h2 := h (s.blowup_stage_index j) (s.blowup_stage_lt_length hj) x hx'
  rw [compatible_step_projection]
  exact h2

end BlowupSequence_1

end SchemeGeometry_7
