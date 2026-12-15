import Mathlib
import R.EtaleCoordinateChart_M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

variable {α : Type*}

def boundary_sublist (E : List α) (j : ℕ) : List α :=
  match E[j]? with
  | some a => a :: E.eraseIdx j
  | none => E

theorem boundary_sublist_eq_cons_erase (E : List α) (j : ℕ) (hj : j < E.length) :
    boundary_sublist E j = (E[j]'hj) :: E.eraseIdx j := by
  simp [boundary_sublist, List.getElem?_eq_getElem hj]

theorem boundary_sublist_length (E : List α) (j : ℕ) (hj : j < E.length) :
    (boundary_sublist E j).length = E.length := by
  rw [boundary_sublist_eq_cons_erase E j hj, List.length_cons,
    List.length_eraseIdx_add_one hj]

def move_index_to_front (j : ℕ) : ℕ → ℕ
  | 0 => j
  | (i + 1) => if i < j then i else i + 1

theorem move_to_front_zero (j : ℕ) : move_index_to_front j 0 = j := rfl

theorem move_to_front_succ (j i : ℕ) : move_index_to_front j (i + 1) = if i < j then i else i + 1 := rfl

theorem boundary_index_injective (j : ℕ) : Function.Injective (move_index_to_front j) := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ i =>
      exfalso
      simp only [move_index_to_front] at hab
      split_ifs at hab <;> omega
  | succ i =>
    cases b with
    | zero =>
      exfalso
      simp only [move_index_to_front] at hab
      split_ifs at hab <;> omega
    | succ i' =>
      simp only [move_index_to_front] at hab
      split_ifs at hab <;> omega

theorem combined_index_lt_length (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) : move_index_to_front j i < E.length := by
  cases i with
  | zero => exact hj
  | succ n =>
    show (if n < j then n else n + 1) < E.length
    split <;> omega

theorem get_elem_boundary_sublist (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < (boundary_sublist E j).length) :
    (boundary_sublist E j)[i]'hi =
      E[move_index_to_front j i]'(combined_index_lt_length E j hj i (by
        rw [boundary_sublist_length E j hj] at hi; exact hi)) := by
  have hi' : i < E.length := by rw [boundary_sublist_length E j hj] at hi; exact hi
  have hlt : move_index_to_front j i < E.length := combined_index_lt_length E j hj i hi'
  have key : (boundary_sublist E j)[i]? = E[move_index_to_front j i]? := by
    rw [boundary_sublist_eq_cons_erase E j hj]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, move_to_front_zero, List.getElem?_eq_getElem hj]
    | succ m =>
      rw [List.getElem?_cons_succ, move_to_front_succ]
      by_cases hm : m < j
      · rw [if_pos hm]
        simp [List.getElem?_eraseIdx_of_lt, hm]
      · rw [if_neg hm]
        have hm' : j ≤ m := by omega
        simp [List.getElem?_eraseIdx_of_ge, hm']
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at key
  exact Option.some.inj key

def stage_index_1 (j : ℕ) (i : ℕ) : ℕ := if i = j then 0 else if i < j then i + 1 else i

theorem front_index_self (j : ℕ) : stage_index_1 j j = 0 := by
  simp [stage_index_1]

theorem stage_index_injective (j : ℕ) : Function.Injective (stage_index_1 j) := by
  intro a b hab
  simp only [stage_index_1] at hab
  split_ifs at hab <;> omega

theorem boundary_sublist_index_lt (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ) (hi : i < E.length) :
    stage_index_1 j i < (boundary_sublist E j).length := by
  rw [boundary_sublist_length E j hj]
  show (if i = j then 0 else if i < j then i + 1 else i) < E.length
  split_ifs <;> omega

theorem get_boundary_sublist (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) :
    E[i]'hi = (boundary_sublist E j)[stage_index_1 j i]'(boundary_sublist_index_lt E j hj i hi) := by
  rcases lt_trichotomy i j with h | h | h
  · have hb : stage_index_1 j i = i + 1 := by
      simp only [stage_index_1]
      split_ifs <;> omega
    simp [boundary_sublist_eq_cons_erase E j hj, hb, List.getElem_eraseIdx_of_lt, h]
  · subst h
    simp only [boundary_sublist_eq_cons_erase E _ hj, front_index_self, List.getElem_cons_zero]
  · have hb : stage_index_1 j i = i := by
      simp only [stage_index_1]
      split_ifs <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hjk : j ≤ k := by omega
    simp [boundary_sublist_eq_cons_erase E j hj, hb, List.getElem_eraseIdx_of_ge, hjk]

theorem mem_of_mem_boundary_sublist (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ boundary_sublist E j) : D ∈ E := by
  rw [boundary_sublist_eq_cons_erase E j hj] at hD
  rcases List.mem_cons.mp hD with h1 | h2
  · subst h1
    simp
  · exact List.mem_of_mem_eraseIdx h2

private theorem get_elem_or_mem_erase_idx {β : Type*} (l : List β) (j : ℕ) (a : β)
    (ha : a ∈ l) : l[j]? = some a ∨ a ∈ l.eraseIdx j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  exact (eq_or_ne i j).imp (fun h => by rw [← h]; exact hi)
    (fun h => List.mem_eraseIdx_iff_getElem?.2 ⟨i, h, hi⟩)

theorem mem_boundary_sublist (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ E) : D ∈ boundary_sublist E j := by
  rw [boundary_sublist_eq_cons_erase E j hj]
  rcases get_elem_or_mem_erase_idx E j D hD with h | h
  · rw [List.getElem?_eq_getElem hj] at h
    have h_loc_5482 : (E[j]'hj) = D := Option.some.inj h
    rw [h_loc_5482]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr h)

theorem boundary_reindex_injective {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (a : ℕ → Option (Fin m))
    (E E' : List X.IdealSheafData) (σ : ℕ → ℕ)
    (hinj : Function.Injective σ)
    (hlt : ∀ i, i < E'.length → σ i < E.length)
    (h_loc_5482 : ∀ i, ∀ h : i < E'.length, (E'[i]'h) = E[σ i]'(hlt i h))
    (hainj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ i, ∀ h : i < E.length, a i = none → restrict_ideal_sheaf (E[i]'h) U = ⊤)
    (hsome : ∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      restrict_ideal_sheaf (E[i]'h) U = c.coordinate_stratum_ideal_1 {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        (a ∘ σ) i = some t → (a ∘ σ) j = some t → i = j) ∧
      (∀ i, ∀ h : i < E'.length, (a ∘ σ) i = none → restrict_ideal_sheaf (E'[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E'.length, ∀ t : Fin m, (a ∘ σ) i = some t →
        restrict_ideal_sheaf (E'[i]'h) U = c.coordinate_stratum_ideal_1 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t exists_strip_exp_power h_loc_6798
    simp only [Function.comp_apply] at exists_strip_exp_power h_loc_6798
    exact hinj (hainj (σ i) (hlt i hi) (σ j) (hlt j hj) t exists_strip_exp_power h_loc_6798)
  · intro i h hn
    simp only [Function.comp_apply] at hn
    rw [h_loc_5482 i h]
    exact hnone (σ i) (hlt i h) hn
  · intro i h t ht
    simp only [Function.comp_apply] at ht
    rw [h_loc_5482 i h]
    exact hsome (σ i) (hlt i h) t ht

theorem boundary_sublist_over_field {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : ideal_sheaves_over_field p E) :
    ideal_sheaves_over_field p (boundary_sublist E j) := by
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hE.1 D (mem_of_mem_boundary_sublist E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    have hlen : (boundary_sublist E j).length = E.length := boundary_sublist_length E j hj
    have hlt : ∀ i, i < (boundary_sublist E j).length → move_index_to_front j i < E.length := by
      intro i hi
      refine combined_index_lt_length E j hj i ?_
      rw [hlen] at hi
      exact hi
    have h_loc_5482 : ∀ i, ∀ h : i < (boundary_sublist E j).length,
        ((boundary_sublist E j)[i]'h) = E[move_index_to_front j i]'(hlt i h) :=
      fun i h => get_elem_boundary_sublist E j hj i h
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := boundary_reindex_injective c a E (boundary_sublist E j) (move_index_to_front j)
      (boundary_index_injective j) hlt h_loc_5482 h1 h2 h3
    exact ⟨U, hxU, m, c, a ∘ move_index_to_front j, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩

theorem boundary_condition_of_sublist {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : ideal_sheaves_over_field p (boundary_sublist E j)) :
    ideal_sheaves_over_field p E := by
  obtain ⟨eval2_smul_of_is_homogeneous, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hE
  refine ⟨?_, ?_⟩
  · intro D hD
    exact eval2_smul_of_is_homogeneous D (mem_boundary_sublist E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings x
    refine ⟨U, hxU, m, c, a ∘ stage_index_1 j, ?_, ?_, ?_⟩
    · intro i hi i' hi' t hti h_le_7388
      have hb := h1 (stage_index_1 j i) (boundary_sublist_index_lt E j hj i hi) (stage_index_1 j i')
        (boundary_sublist_index_lt E j hj i' hi') t hti h_le_7388
      exact stage_index_injective j hb
    · intro i hi hnone
      rw [get_boundary_sublist E j hj i hi]
      exact h2 (stage_index_1 j i) (boundary_sublist_index_lt E j hj i hi) hnone
    · intro i hi t hsome
      rw [get_boundary_sublist E j hj i hi]
      exact h3 (stage_index_1 j i) (boundary_sublist_index_lt E j hj i hi) t hsome

theorem resolution_condition_sublist {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (int_109 : boundary_resolution_condition p Z E) :
    boundary_resolution_condition p Z (boundary_sublist E j) := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, hZU⟩ := int_109 x hx
  have hlt : ∀ i, i < (boundary_sublist E j).length → move_index_to_front j i < E.length := by
    intro i hi
    rw [boundary_sublist_length E j hj] at hi
    exact combined_index_lt_length E j hj i hi
  have h_loc_5482 : ∀ i, ∀ h : i < (boundary_sublist E j).length,
      ((boundary_sublist E j)[i]'h) = E[move_index_to_front j i]'(hlt i h) := by
    intro i h
    exact get_elem_boundary_sublist E j hj i h
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ :=
    boundary_reindex_injective c a E (boundary_sublist E j) (move_index_to_front j) (boundary_index_injective j)
      hlt h_loc_5482 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ move_index_to_front j, S, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, hZU⟩

theorem boundary_resolution_of_sublist {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (int_109 : boundary_resolution_condition p Z (boundary_sublist E j)) :
    boundary_resolution_condition p Z E := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := int_109 x hx
  have hlt : ∀ i, i < E.length → stage_index_1 j i < (boundary_sublist E j).length :=
    fun i hi => boundary_sublist_index_lt E j hj i hi
  have h_loc_5482 : ∀ i, ∀ h : i < E.length,
      (E[i]'h) = (boundary_sublist E j)[stage_index_1 j i]'(hlt i h) :=
    fun i h => get_boundary_sublist E j hj i h
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := boundary_reindex_injective c a (boundary_sublist E j) E (stage_index_1 j)
    (stage_index_injective j) hlt h_loc_5482 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ stage_index_1 j, S, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h4⟩

end SchemeGeometry_7
