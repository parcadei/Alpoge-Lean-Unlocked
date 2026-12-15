import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ}

private lemma index_sign_some_some (a b : Fin d) :
    con_101 (some a) (some b) = if (a : ℕ) < b then 1 else if (b : ℕ) < a then -1 else 0 := by
  simp only [con_101]
  split_ifs with h₁ h₂
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((b : ℕ) : ℤ) - (a : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma lift_none_left (y : Option (Fin d)) : con_101 none y = 0 := rfl

private lemma lift_succ_none (x : Option (Fin d)) : con_101 x none = 0 := by
  cases x <;> rfl

private lemma option_step_add (x y z : Option (Fin d))
    (hxy : ∀ c ∈ x, ∀ a ∈ y, c ≠ a) (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b)
    (hyz : ∀ a ∈ y, ∀ b ∈ z, a ≠ b) (h_le_3334 : y ≠ none ∨ z ≠ none)
    (hx : x ≠ none ∨ (y ≠ none ∧ z ≠ none)) :
    con_101 x y + con_101 y z - con_101 x z = 1 ∨ con_101 x y + con_101 y z - con_101 x z = -1 := by
  have com_102 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases y with _ | a <;> rcases z with _ | b
  · simp at h_le_3334
  · simp at hx
  · simp at hx
  · have := com_102 a b (hyz a rfl b rfl)
    simp only [lift_none_left, index_sign_some_some]
    split_ifs <;> omega
  · simp at h_le_3334
  · have := com_102 c b (hxz c rfl b rfl)
    simp only [lift_none_left, lift_succ_none, index_sign_some_some]
    split_ifs <;> omega
  · have := com_102 c a (hxy c rfl a rfl)
    simp only [lift_succ_none, index_sign_some_some]
    split_ifs <;> omega
  · have := com_102 a b (hyz a rfl b rfl)
    have := com_102 c b (hxz c rfl b rfl)
    have := com_102 c a (hxy c rfl a rfl)
    simp only [index_sign_some_some]
    split_ifs <;> omega

private lemma option_step_sub_via_some (x z : Option (Fin d)) (a : Fin d)
    (hxa : ∀ c ∈ x, (a : ℕ) = c + 1) (hx0 : x = none → (a : ℕ) = 0) (hza : z ≠ some a)
    (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b) (hz : x = none → z ≠ none) :
    con_101 x (some a) + con_101 (some a) z - con_101 x z = 1 := by
  have com_102 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases z with _ | b
  · exact absurd rfl (hz rfl)
  · have h0 := hx0 rfl
    have := com_102 b a fun h => hza (h ▸ rfl)
    simp only [lift_none_left, index_sign_some_some]
    split_ifs <;> omega
  · have := hxa c rfl
    simp only [lift_succ_none, index_sign_some_some]
    split_ifs <;> omega
  · have := hxa c rfl
    have := com_102 b a fun h => hza (h ▸ rfl)
    have := com_102 c b (hxz c rfl b rfl)
    simp only [index_sign_some_some]
    split_ifs <;> omega

private lemma empty_word_weight : exists_eventual_affine_exponent ([] : List (Fin d)) = 1 := by
  simp [exists_eventual_affine_exponent]

private lemma last_ne_head_of_compatible_append {u v : List (Fin d)} (h : CompatibleValuationFamily (u ++ v)) :
    ∀ c ∈ u.getLast?, ∀ a ∈ v.head?, c ≠ a :=
  (List.isChain_append.1 h).2.2

private lemma fin_range_is_chain_succ (n : ℕ) :
    (List.finRange n).IsChain fun a b : Fin n => (b : ℕ) = a + 1 :=
  List.isChain_iff_getElem.2 fun i h => by simp

private lemma compatible_fin_range (n : ℕ) : CompatibleValuationFamily (List.finRange n) :=
  (fin_range_is_chain_succ n).imp fun a b h hab => by subst hab; omega

private lemma fin_range_card_bound (n : ℕ) : card_le_of_derivative_lower_bound (d := n) Finset.univ = exists_eventual_affine_exponent (List.finRange n) := by
  simp [card_le_of_derivative_lower_bound]

private lemma get_last_fin_range (n : ℕ) :
    (List.finRange (n + 1)).getLast? = some (Fin.last n) := by
  simp [List.getLast?_eq_getElem?, Fin.ext_iff]

private lemma head_fin_range (n : ℕ) : (List.finRange (n + 1)).head? = some 0 := by
  simp [List.finRange_succ]

theorem finite_range_criterion : structural_condition_9 := by
  intro hN hB hC d
  obtain ⟨-, -, hinv, hsplit, h_loc_18050⟩ := hB (d + 2)
  refine ⟨hinv, ?_, ?_, fun g _ h hh => hC d g h hh⟩
  · intro g h hg hh hgh
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    obtain ⟨l', hl', rfl⟩ := (hN (d + 2) h).exists
    obtain ⟨u, v, w, rfl, rfl, hvw⟩ := hsplit l l'
    rw [h_loc_18050 u v w hl hl' hvw]
    refine option_step_add _ _ _ (last_ne_head_of_compatible_append hl)
      (last_ne_head_of_compatible_append hl') (fun a ha b hb hab => hvw a ha (hab ▸ hb)) ?_ ?_
    · by_contra hcon
      simp only [ne_eq, List.head?_eq_none_iff, not_not, not_or] at hcon
      obtain ⟨rfl, rfl⟩ := hcon
      exact hgh rfl
    · by_contra hcon
      simp only [ne_eq, List.getLast?_eq_none_iff, List.head?_eq_none_iff, not_or, not_and,
        not_not] at hcon
      obtain ⟨rfl, hcon⟩ := hcon
      by_cases wed_100 : v = []
      · subst wed_100
        exact hg (by simp [empty_word_weight])
      · exact hh (by simp [hcon wed_100, empty_word_weight])
  · intro g hg hgd
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    rw [fin_range_card_bound] at hgd ⊢
    obtain ⟨u, v, w, huv, rfl, hvw⟩ := hsplit (List.finRange (d + 2)) l
    have h_loc_10644 := compatible_fin_range (d + 2)
    rw [huv] at h_loc_10644 hgd ⊢
    rw [h_loc_18050 u v w h_loc_10644 hl hvw]
    have hsucc := fin_range_is_chain_succ (d + 2)
    rw [huv] at hsucc
    have h_le_7776 := (List.isChain_append.1 hsucc).2.2
    rcases v with _ | ⟨a, v⟩
    · rw [List.append_nil] at huv hgd
      have hlast : u.getLast? = some (Fin.last (d + 1)) := by rw [← huv, get_last_fin_range]
      have hw : w ≠ [] := by
        rintro rfl
        exact hgd (by simp)
      obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw
      have hb := last_ne_head_of_compatible_append hl _ hlast b rfl
      rw [hlast]
      simp only [List.head?_nil, List.head?_cons, lift_none_left, lift_succ_none, index_sign_some_some,
        Fin.val_last, zero_add, zero_sub]
      have hb' : (b : ℕ) ≠ d + 1 := fun h => hb (Fin.ext (by simp [h]))
      have := b.isLt
      split_ifs <;> omega
    · refine option_step_sub_via_some _ _ a (fun c hc => h_le_7776 c hc a rfl) ?_ (hvw a rfl)
        (last_ne_head_of_compatible_append hl) ?_
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        have h0 : (List.finRange (d + 2)).head? = some 0 := head_fin_range (d + 1)
        rw [huv] at h0
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h0
        simp [h0]
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        rw [ne_eq, List.head?_eq_none_iff]
        rintro rfl
        exact hg (by simp [empty_word_weight])

end w_arith.PolynomialLinearAlgebra_1.Order
