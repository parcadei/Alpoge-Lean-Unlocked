import P.ModelLiftingPrinciples_M72197

open w_arith.PolynomialLinearAlgebra_1.Order

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma remaining_edges_sublist (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (translation_bound_of_steps ε v l).2.Sublist l
  | _, [] => by simp [translation_bound_of_steps]
  | v, i :: l => by
    unfold translation_bound_of_steps
    split_ifs
    · exact (remaining_edges_sublist ε _ l).cons_cons i
    · exact (remaining_edges_sublist ε v l).cons i

private lemma translation_steps_append (ε : Fin d → Sym2 V) : ∀ (v : V) (u w : List (Fin d)),
    translation_bound_of_steps ε v (u ++ w) = ((translation_bound_of_steps ε (translation_bound_of_steps ε v u).1 w).1, (translation_bound_of_steps ε v u).2 ++ (translation_bound_of_steps ε (translation_bound_of_steps ε v u).1 w).2)
  | _, [], _ => by simp [translation_bound_of_steps]
  | v, i :: u, w => by
    simp only [List.cons_append, translation_bound_of_steps]
    split_ifs <;> simp [translation_steps_append ε _ u w]

private lemma translation_prefix_mem (ε : Fin d → Sym2 V) (v : V) (u w : List (Fin d)) (c : Fin d)
    (h : (translation_bound_of_steps ε v (u ++ c :: w)).2 = u ++ c :: w) : (translation_bound_of_steps ε v u).1 ∈ ε c := by
  rw [translation_steps_append] at h
  have h1 := (remaining_edges_sublist ε v u).length_le
  have h2 := (remaining_edges_sublist ε (translation_bound_of_steps ε v u).1 (c :: w)).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hc : (translation_bound_of_steps ε (translation_bound_of_steps ε v u).1 (c :: w)).2.length = (c :: w).length := by omega
  by_contra hx
  have h3 := (remaining_edges_sublist ε (translation_bound_of_steps ε v u).1 w).length_le
  simp only [translation_bound_of_steps, hx, ↓reduceIte, List.length_cons] at hc
  omega

private lemma exists_head_of_translation (ε : Fin d → Sym2 V) : ∀ (L : List (Fin d)), L.Pairwise (· < ·) →
    ∀ (v : V) (u com_108 : List (Fin d)), (translation_bound_of_steps ε v L).2 = u ++ com_108 → ∀ j ∈ L, (translation_bound_of_steps ε v u).1 ∈ ε j →
      (∀ a ∈ u.getLast?, a < j) → ∃ b, com_108.head? = some b ∧ b ≤ j
  | [], _, v, u, com_108, _, j, hj, _, _ => by simp at hj
  | i :: L, hL, v, u, com_108, hK, j, hj, hx, ha => by
    rw [List.pairwise_cons] at hL
    have hsub : ∀ w, ∀ a ∈ (translation_bound_of_steps ε w L).2, i < a := fun w a ha => hL.1 a ((remaining_edges_sublist ε w L).subset ha)
    by_cases wed_100 : v ∈ ε i
    · simp only [translation_bound_of_steps, wed_100, ↓reduceIte] at hK
      rcases u with _ | ⟨i', u'⟩
      · simp only [List.nil_append] at hK
        refine ⟨i, by rw [← hK]; rfl, ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact le_rfl
        · exact (hL.1 j hj).le
      · simp only [List.cons_append, List.cons.injEq] at hK
        obtain ⟨hii, hK⟩ := hK
        subst hii
        have hx' : (translation_bound_of_steps ε (flat_condition_transpose (ε i) v) u').1 ∈ ε j := by simpa [translation_bound_of_steps, wed_100] using hx
        rcases List.mem_cons.1 hj with hji | hj
        · exfalso
          subst hji
          rcases u' with _ | ⟨a, u''⟩
          · exact lt_irrefl _ (ha _ (by simp))
          · have hlast : (a :: u'').getLast (by simp) ∈ (translation_bound_of_steps ε (flat_condition_transpose (ε j) v) L).2 := by
              rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
            have h1 := hsub _ _ hlast
            have h2 := ha ((a :: u'').getLast (by simp)) (by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]; rfl)
            exact lt_asymm h1 h2
        · refine exists_head_of_translation ε L hL.2 _ u' com_108 hK j hj hx' ?_
          intro a idempotent_1
          rcases u' with _ | ⟨b, u''⟩
          · simp at idempotent_1
          · exact ha a (by rw [List.getLast?_cons_cons]; exact idempotent_1)
    · simp only [translation_bound_of_steps, wed_100, ↓reduceIte] at hK
      rcases List.mem_cons.1 hj with hji | hj
      · exfalso
        subst hji
        rcases u with _ | ⟨a, u'⟩
        · exact wed_100 (by simpa [translation_bound_of_steps] using hx)
        · have hlast : (a :: u').getLast (by simp) ∈ (translation_bound_of_steps ε v L).2 := by
            rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
          have h1 := hsub _ _ hlast
          have h2 := ha ((a :: u').getLast (by simp)) (by rw [List.getLast?_eq_some_getLast (by simp)]; rfl)
          exact lt_asymm h1 h2
      · exact exists_head_of_translation ε L hL.2 v u com_108 hK j hj hx ha

private lemma index_sign_eq_one_of_lt {a b : Fin d} (h : a < b) : con_101 (some a) (some b) = 1 := by
  simp only [con_101]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma sign_eq_neg_one_of_gt {a b : Fin d} (h : b < a) : con_101 (some a) (some b) = -1 := by
  simp only [con_101]
  exact Int.sign_eq_neg_one_of_neg (by have := Fin.lt_def.1 h; omega)

theorem integer_list_principle : comparison_condition := by
  intro hNF h_subset_119 hW d V _ _ ε S v h hh hp1 hpd
  obtain ⟨hwl, -, -, -, hg⟩ := hW d V ε v
  obtain ⟨-, -, -, finsupp_identity, matrix_submodule_bound⟩ := h_subset_119 (d + 2)
  have h_le_610 : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hKs : (translation_bound_of_steps ε v ((List.finRange (d + 2)).filter (· ∈ S))).2.Pairwise (· < ·) :=
    h_le_610.sublist (remaining_edges_sublist ε v _)
  have hδ : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S) = exists_eventual_affine_exponent (translation_bound_of_steps ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 := (hwl _).2
  have hr : CompatibleValuationFamily (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v h)) ∧ exists_eventual_affine_exponent (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v h)) = exists_real_invertible_intertwiner ε v h := by
    unfold exists_extension_matrix_data
    exact Classical.epsilon_spec (p := fun l => CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = exists_real_invertible_intertwiner ε v h) (hNF _ _).exists
  have h_le_267 := (hg h).2.2.2.1
  have hpS := ((hg h).2.2.2.2.2 S hh).1
  have hrS : ∀ i ∈ exists_extension_matrix_data (exists_real_invertible_intertwiner ε v h), i ∈ S := ((hW d V ε v).2.2.2.2 (exists_real_invertible_intertwiner ε v h)).2.2.2.2.2 S hpS |>.2
  obtain ⟨u, v', w', hK, hr', eva_108⟩ := finsupp_identity (translation_bound_of_steps ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v h))
  rw [hδ, ← hr.2, hK, hr', matrix_submodule_bound u v' w' (hK ▸ hKs.imp ne_of_lt |>.isChain) (hr' ▸ hr.1) eva_108]
  have h_loc_3768 := exists_head_of_translation ε _ h_le_610 v u v' hK
  have h_loc_11950 : ∀ a ∈ u.getLast?, ∀ b ∈ v'.head?, a < b := by
    rw [hK, List.pairwise_append] at hKs
    intro a ha b hb
    exact hKs.2.2 a (List.mem_of_getLast? ha) b (List.mem_of_mem_head? hb)
  rcases w' with _ | ⟨c, w''⟩
  · rcases v' with _ | ⟨b, v''⟩
    · exact absurd (by rw [← hr.2, hr', ← hK, hδ]) hpd
    · rcases hu : u.getLast? with _ | a
      · rw [List.getLast?_eq_none_iff] at hu
        subst hu
        exact absurd (by rw [← hr.2, hr']; rfl) hp1
      · simp only [List.head?_cons, List.head?_nil]
        rw [index_sign_eq_one_of_lt (h_loc_11950 a (by simp [hu]) b rfl)]
        simp [con_101]
  · have hx : (translation_bound_of_steps ε v u).1 ∈ ε c := translation_prefix_mem ε v u w'' c (by rw [← hr']; exact h_le_267)
    have extension_size_le : c ∈ (List.finRange (d + 2)).filter (· ∈ S) := by
      simpa using hrS c (by rw [hr']; simp)
    have hbc : ∀ b, v'.head? = some b → b ≠ c := fun b hb hbc => eva_108 b hb (by simp [hbc])
    rcases hu : u.getLast? with _ | a
    · obtain ⟨b, hb, h_loc_11299⟩ := h_loc_3768 c extension_size_le hx (by simp [hu])
      rw [hb, List.head?_cons, index_sign_eq_one_of_lt (lt_of_le_of_ne h_loc_11299 (hbc b hb))]
      simp [con_101]
    · have hac : a ≠ c := by
        have := (hr' ▸ hr.1 : CompatibleValuationFamily (u ++ c :: w''))
        rw [CompatibleValuationFamily, List.isChain_append] at this
        exact this.2.2 a (by simp [hu]) c rfl
      rcases lt_or_gt_of_ne hac with hlt | hlt
      · obtain ⟨b, hb, h_loc_11299⟩ := h_loc_3768 c extension_size_le hx (by simpa [hu] using hlt)
        rw [hb, List.head?_cons, index_sign_eq_one_of_lt (h_loc_11950 a (by simp [hu]) b (by simp [hb])),
          index_sign_eq_one_of_lt (lt_of_le_of_ne h_loc_11299 (hbc b hb)), index_sign_eq_one_of_lt hlt]
        norm_num
      · rcases wed_100 : v'.head? with _ | b
        · rw [List.head?_cons, sign_eq_neg_one_of_gt hlt]
          simp [con_101]
        · have hab := h_loc_11950 a (by simp [hu]) b (by simp [wed_100])
          rw [List.head?_cons, index_sign_eq_one_of_lt hab, sign_eq_neg_one_of_gt (hlt.trans hab), sign_eq_neg_one_of_gt hlt]
          norm_num

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
