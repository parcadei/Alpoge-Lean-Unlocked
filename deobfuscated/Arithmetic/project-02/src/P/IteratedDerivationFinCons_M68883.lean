import P.ModelLiftingPrinciples_M40020

namespace w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ}

private lemma gen_mul_self (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma generator_mul_involutive (x : Fin d) (g : DirectionalValuationData d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, gen_mul_self, one_mul]

private lemma empty_word_weight : exists_eventual_affine_exponent ([] : List (Fin d)) = 1 := by simp [exists_eventual_affine_exponent]

private lemma iterated_derivation_fin_cons (x : Fin d) (l : List (Fin d)) : exists_eventual_affine_exponent (x :: l) = gen x * exists_eventual_affine_exponent l := by
  simp [exists_eventual_affine_exponent]

private lemma list_product_append (l m : List (Fin d)) : exists_eventual_affine_exponent (l ++ m) = exists_eventual_affine_exponent l * exists_eventual_affine_exponent m := by
  simp [exists_eventual_affine_exponent]

private lemma list_weight_cons (x : Fin d) (l : List (Fin d)) :
    mul_eq_map_inv_of_inv_eq (x :: l) = con_101 (some x) l.head? + mul_eq_map_inv_of_inv_eq l := by
  cases l <;> rfl

private lemma pair_sign_some (x y : Fin d) : con_101 (some x) (some y) =
    if (x : ℕ) < y then 1 else if (y : ℕ) < x then -1 else 0 := by
  show Int.sign (((y : ℕ) : ℤ) - (x : ℕ)) = _
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((y : ℕ) : ℤ) - (x : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma pairing_eq_right_of_order {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    con_101 (some x) (some y) = con_101 (some x) (some z) := by
  have h_loc_8140 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have h_loc_7375 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [pair_sign_some] <;>
    split_ifs <;> omega

private lemma pairing_eq_left_of_order {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    con_101 (some y) (some x) = con_101 (some z) (some x) := by
  have h_loc_8140 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have h_loc_7375 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [pair_sign_some] <;>
    split_ifs <;> omega

private lemma pairing_eq_of_adjacent_indices {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    con_101 (some x) (some y) + con_101 (some y) (some z) = con_101 (some x) (some z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [pair_sign_some] <;> split_ifs <;> omega

private lemma eq_of_two_choices {a b x y z : Fin d} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hzx : z ≠ x) (hxy : x ≠ y) : z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hzx | exact absurd rfl hxy

private lemma chain_sum_eq_endpoint_sign {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∀ (B : List (Fin d)) (x : Fin d), CompatibleValuationFamily (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      mul_eq_map_inv_of_inv_eq (x :: B) = con_101 (some x) (some ((x :: B).getLast (List.cons_ne_nil x B)))
  | [], x, _, _ => by simp [mul_eq_map_inv_of_inv_eq, pair_sign_some]
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := chain_sum_eq_endpoint_sign hab B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    rw [show mul_eq_map_inv_of_inv_eq (x :: y :: B) = con_101 (some x) (some y) + mul_eq_map_inv_of_inv_eq (y :: B) from rfl, ih,
      List.getLast_cons_cons]
    exact pairing_eq_of_adjacent_indices hab (hx x (by simp)) (hx y (by simp))
      (hx _ (List.mem_cons_of_mem _ (List.getLast_mem _)))

private lemma coordinate_automorphism_gen {a b : Fin d} {φ : MulAut (DirectionalValuationData d)} (hφ : is_coordinate_automorphism a b φ) (x : Fin d)
    (hx : x = a ∨ x = b) : φ (gen x) = gen b * gen a * gen x := by
  rcases hx with rfl | rfl
  · rw [hφ.2.1, mul_assoc, gen_mul_self, mul_one]
  · rw [hφ.2.2.1]

private lemma gen_pair_mul_gen_mul_pair {a b : Fin d} (x : Fin d) (hx : x = a ∨ x = b) :
    gen b * gen a * gen x * (gen b * gen a) = gen x := by
  rcases hx with rfl | rfl <;> simp only [mul_assoc, gen_mul_self, generator_mul_involutive, mul_one]

private lemma closed_word_map {a b : Fin d} {φ : MulAut (DirectionalValuationData d)} (hφ : is_coordinate_automorphism a b φ) :
    ∀ (B : List (Fin d)) (x : Fin d), CompatibleValuationFamily (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      ((x :: B).getLast (List.cons_ne_nil x B) = x → φ (exists_eventual_affine_exponent (x :: B)) = gen b * gen a * exists_eventual_affine_exponent (x :: B)) ∧
      ((x :: B).getLast (List.cons_ne_nil x B) ≠ x → φ (exists_eventual_affine_exponent (x :: B)) = exists_eventual_affine_exponent (x :: B))
  | [], x, _, hx => by
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp only [iterated_derivation_fin_cons, empty_word_weight, mul_one]
    exact coordinate_automorphism_gen hφ x (hx x (by simp))
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := closed_word_map hφ B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have hxab := hx x (by simp)
    have h_mem_1005 := hx y (by simp)
    have h_loc_1343 := hx _ (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil y B)))
    rw [List.getLast_cons_cons]
    constructor
    · intro hzx
      have hzy : (y :: B).getLast (List.cons_ne_nil y B) ≠ y := by
        rw [hzx]
        exact hr'.1
      rw [iterated_derivation_fin_cons, map_mul, ih.2 hzy, coordinate_automorphism_gen hφ x hxab, mul_assoc (gen b * gen a)]
    · intro hzx
      have hzy := eq_of_two_choices hxab h_mem_1005 h_loc_1343 hzx hr'.1
      rw [iterated_derivation_fin_cons, map_mul, ih.1 hzy, coordinate_automorphism_gen hφ x hxab]
      calc gen b * gen a * gen x * (gen b * gen a * exists_eventual_affine_exponent (y :: B))
          = gen b * gen a * gen x * (gen b * gen a) * exists_eventual_affine_exponent (y :: B) := by simp only [mul_assoc]
        _ = gen x * exists_eventual_affine_exponent (y :: B) := by rw [gen_pair_mul_gen_mul_pair x hxab]

private lemma exists_compatible_pair_family {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (DirectionalValuationData d)}
    (hφ : is_coordinate_automorphism a b φ) (x : Fin d) (B : List (Fin d)) (hr : CompatibleValuationFamily (x :: B))
    (hx : ∀ y ∈ x :: B, y = a ∨ y = b) :
    ∃ c C, CompatibleValuationFamily (c :: C) ∧ (∀ y ∈ c :: C, y = a ∨ y = b) ∧ exists_eventual_affine_exponent (c :: C) = φ (exists_eventual_affine_exponent (x :: B)) ∧
      mul_eq_map_inv_of_inv_eq (c :: C) = mul_eq_map_inv_of_inv_eq (x :: B) := by
  have eva_108 : a ≠ b := fun h => by rw [h] at hab; omega
  have h_loc_10227 := closed_word_map hφ B x hr hx
  have h_loc_9423 := chain_sum_eq_endpoint_sign hab B x hr hx
  by_cases hzx : (x :: B).getLast (List.cons_ne_nil x B) = x
  · rcases hx x (by simp) with hxa | hxb
    · subst hxa
      rcases B with _ | ⟨y, C⟩
      · refine ⟨b, [], List.isChain_singleton _, by simp, ?_, rfl⟩
        rw [iterated_derivation_fin_cons, iterated_derivation_fin_cons, empty_word_weight, mul_one, mul_one, hφ.2.1]
      · have hr' := List.isChain_cons_cons.mp hr
        have hy : y = b := by
          rcases hx y (by simp) with h | h
          · exact absurd h.symm hr'.1
          · exact h
        subst hy
        rcases C with _ | ⟨w, D⟩
        · exact absurd (by simpa using hzx) eva_108.symm
        · have h_le_2091 := List.isChain_cons_cons.mp hr'.2
          have h_mem_1693 : ∀ t ∈ w :: D, t = x ∨ t = y := fun t ht => hx t (by simp [ht])
          have hw : w = x := by
            rcases h_mem_1693 w (by simp) with h | h
            · exact h
            · exact absurd h.symm h_le_2091.1
          refine ⟨w, D, h_le_2091.2, h_mem_1693, ?_, ?_⟩
          · rw [h_loc_10227.1 hzx]
            simp only [iterated_derivation_fin_cons, mul_assoc, generator_mul_involutive]
          · rw [chain_sum_eq_endpoint_sign hab D w h_le_2091.2 h_mem_1693, h_loc_9423, hzx]
            simp only [List.getLast_cons_cons] at hzx
            rw [hzx, hw]
    · subst hxb
      refine ⟨x, a :: x :: B, ?_, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨eva_108.symm, List.isChain_cons_cons.mpr ⟨eva_108, hr⟩⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact hx t (by simp [h])
      · rw [h_loc_10227.1 hzx, iterated_derivation_fin_cons, iterated_derivation_fin_cons, mul_assoc]
      · have hB' : CompatibleValuationFamily (x :: a :: x :: B) :=
          List.isChain_cons_cons.mpr ⟨eva_108.symm, List.isChain_cons_cons.mpr ⟨eva_108, hr⟩⟩
        have hab' : ∀ t ∈ x :: a :: x :: B, t = a ∨ t = x := by
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact hx t (by simp [h])
        rw [chain_sum_eq_endpoint_sign hab (a :: x :: B) x hB' hab', h_loc_9423, List.getLast_cons_cons,
          List.getLast_cons_cons]
  · exact ⟨x, B, hr, hx, (h_loc_10227.2 hzx).symm, rfl⟩

private lemma exists_initial_segment_decomposition (a b : Fin d) :
    ∀ l : List (Fin d), ∃ B m, l = B ++ m ∧ (∀ y ∈ B, y = a ∨ y = b) ∧
      ∀ y ∈ m.head?, ¬ (y = a ∨ y = b)
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | x :: l => by
    by_cases hx : x = a ∨ x = b
    · obtain ⟨B, m, rfl, hB, hm⟩ := exists_initial_segment_decomposition a b l
      exact ⟨x :: B, m, rfl, by simpa [hx] using hB, hm⟩
    · exact ⟨[], x :: l, rfl, by simp, fun y hy => by simp at hy; exact hy ▸ hx⟩

private lemma exists_lift_with_prescribed_value (hB : PolynomialIdentityWitness) {a b : Fin d} (hab : (b : ℕ) = a + 1)
    {φ : MulAut (DirectionalValuationData d)} (hφ : is_coordinate_automorphism a b φ) :
    ∀ (n : ℕ) (l : List (Fin d)), l.length ≤ n → CompatibleValuationFamily l → ∃ l', CompatibleValuationFamily l' ∧ exists_eventual_affine_exponent l' = φ (exists_eventual_affine_exponent l) ∧
      mul_eq_map_inv_of_inv_eq l' = mul_eq_map_inv_of_inv_eq l ∧ (l = [] → l' = []) ∧
      (∀ y, l.head? = some y → y ≠ a → y ≠ b → l'.head? = some y) ∧
      (∀ y, l.head? = some y → (y = a ∨ y = b) → ∃ y', l'.head? = some y' ∧ (y' = a ∨ y' = b)) := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have h : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h
    exact ⟨[], List.isChain_nil, by simp [empty_word_weight], rfl, fun _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro l hl h_loc_10644
    obtain ⟨B, m, rfl, h_arg_14196, hm⟩ := exists_initial_segment_decomposition a b l
    rcases B with _ | ⟨x, B⟩
    · rcases m with _ | ⟨x, m⟩
      · exact ⟨[], List.isChain_nil, by simp [empty_word_weight], rfl, fun _ => rfl, by simp, by simp⟩
      · have hx : ¬ (x = a ∨ x = b) := hm x rfl
        push Not at hx
        have h_loc_13533 : CompatibleValuationFamily (x :: m) := h_loc_10644
        have hlen : m.length ≤ n := by simp at hl; omega
        obtain ⟨m', hr', hw', ht', hnil, hout, combine_arithmetic_bounds⟩ := ih m hlen (List.isChain_cons.mp h_loc_13533).2
        have hhead : ∀ y ∈ m'.head?, x ≠ y := by
          intro y hy
          rcases h_le_3312 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp h_le_3312)] at hy
            simp at hy
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', h_arg_6888⟩ := combine_arithmetic_bounds w h_le_3312 hw
              rw [hy'] at hy
              have h_loc_7969 : y' = y := Option.some.inj hy
              rw [← h_loc_7969]
              rintro rfl
              rcases h_arg_6888 with h | h
              · exact hx.1 h
              · exact hx.2 h
            · push Not at hw
              rw [hout w h_le_3312 hw.1 hw.2] at hy
              have hwy : w = y := Option.some.inj hy
              rw [← hwy]
              exact (List.isChain_cons.mp h_loc_13533).1 w h_le_3312
        have exists_square_parameter_configuration : con_101 (some x) m'.head? = con_101 (some x) m.head? := by
          rcases h_le_3312 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp h_le_3312)]
            rfl
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', h_arg_6888⟩ := combine_arithmetic_bounds w h_le_3312 hw
              rw [hy']
              exact pairing_eq_right_of_order hab hx.1 hx.2 h_arg_6888 hw
            · push Not at hw
              rw [hout w h_le_3312 hw.1 hw.2]
        refine ⟨x :: m', List.isChain_cons.mpr ⟨hhead, hr'⟩, ?_, ?_, by simp, ?_, ?_⟩
        · rw [List.nil_append, iterated_derivation_fin_cons, iterated_derivation_fin_cons, map_mul, hw', hφ.2.2.2 x hx.1 hx.2]
        · rw [List.nil_append]
          rw [list_weight_cons, list_weight_cons, exists_square_parameter_configuration, ht']
        · intro y hy _ _
          simpa using hy
        · intro y hy h_mem_1005
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hy
          subst hy
          exact absurd h_mem_1005 (by push Not; exact hx)
    · have h_loc_13533 := List.isChain_append.mp h_loc_10644
      obtain ⟨h_loc_7462, hrm, -⟩ := h_loc_13533
      have hlen : m.length ≤ n := by simp at hl; omega
      obtain ⟨m', hr', hw', ht', hnil, hout, -⟩ := ih m hlen hrm
      have hmm : m'.head? = m.head? := by
        rcases h_le_3312 : m.head? with _ | w
        · rw [hnil (List.head?_eq_none_iff.mp h_le_3312)]
          rfl
        · have hw := hm w h_le_3312
          push Not at hw
          exact hout w h_le_3312 hw.1 hw.2
      obtain ⟨c, C, h_loc_1135, h_arg_3002, h_loc_23529, h_le_6820⟩ := exists_compatible_pair_family hab hφ x B h_loc_7462 h_arg_14196
      have hlast : ∀ p q : Fin d, (p = a ∨ p = b) → (q = a ∨ q = b) →
          con_101 (some p) m.head? = con_101 (some q) m.head? := by
        intro p q hp hq
        rcases h_le_3312 : m.head? with _ | w
        · rfl
        · have hw := hm w h_le_3312
          push Not at hw
          exact pairing_eq_left_of_order hab hw.1 hw.2 hp hq
      refine ⟨(c :: C) ++ m', ?_, ?_, ?_, by simp, ?_, ?_⟩
      · refine List.isChain_append.mpr ⟨h_loc_1135, hr', fun p hp q hq => ?_⟩
        rw [hmm] at hq
        have hpab := h_arg_3002 p (List.mem_of_getLast? hp)
        rintro rfl
        exact hm p hq hpab
      · rw [list_product_append, list_product_append, map_mul, h_loc_23529, hw']
      · rw [(hB d).2.1 (c :: C) m', (hB d).2.1 (x :: B) m, h_le_6820, ht', hmm,
          List.getLast?_eq_some_getLast (List.cons_ne_nil c C),
          List.getLast?_eq_some_getLast (List.cons_ne_nil x B),
          hlast _ _ (h_arg_3002 _ (List.getLast_mem _)) (h_arg_14196 _ (List.getLast_mem _))]
      · intro y hy hya hyb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy
        rcases h_arg_14196 x (by simp) with h | h
        · exact absurd (hy.symm.trans h) hya
        · exact absurd (hy.symm.trans h) hyb
      · intro y _ _
        exact ⟨c, rfl, h_arg_3002 c (by simp)⟩

theorem integer_group_property : algebraic_condition_1 := by
  intro hNF hB d a b φ hφ g
  obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hNF d g
  obtain ⟨l', hr', hw', ht', -⟩ := exists_lift_with_prescribed_value hB hφ.1 hφ l.length l le_rfl hl
  rw [← hw', (hB d).1 l' hr', (hB d).1 l hl, ht']

end w_arith.PolynomialLinearAlgebra_1.Order
