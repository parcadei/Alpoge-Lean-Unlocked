import P.ModelLiftingPrinciples_M72197
import P.GroupPairingSelf_M26258

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.FintypeFinset

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma coloring_aut_conjugation {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.DirectionalValuationData (d + 2))}
    (hφ : preserves_valuation_coloring col m φ) (a : Fin (d + 2)) (l : List (Fin (d + 2))) (hl : ∀ i ∈ l, col i = col a) :
    φ (exists_eventual_affine_exponent l) = (card_le_of_derivative_lower_bound (bal_100 col a) ^ m)⁻¹ * exists_eventual_affine_exponent l * card_le_of_derivative_lower_bound (bal_100 col a) ^ m := by
  induction l with
  | nil => simp [exists_eventual_affine_exponent]
  | cons i l ih =>
    have hb : bal_100 col i = bal_100 col a := by
      unfold bal_100
      rw [hl i (by simp)]
    have hw : exists_eventual_affine_exponent (i :: l) = gen i * exists_eventual_affine_exponent l := by simp [exists_eventual_affine_exponent]
    rw [hw, map_mul, hφ i, hb, ih fun j hj => hl j (by simp [hj])]
    group

omit [Fintype V] in
private lemma transpose_apply_of_not_mem {e : Sym2 V} {v : V} (h : v ∉ e) : flat_condition_transpose e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private lemma paired_step_generator (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.DirectionalValuationData (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : preserves_valuation_coloring col m φ)
    (v : V) (i : Fin (d + 2)) : paired_branch_step ε v (φ (gen i)) = flat_condition_transpose (ε i) v := by
  rw [hφ i, paired_branch_step_mul hW ε, paired_branch_step_mul hW ε, inverse_power_fixes_vector hW ε m hm, paired_branch_pow_factorial_eq hW ε m hm,
    ((hW d V ε v).2.2.2.1 i).1]

private lemma branch_fixed_of_not_mem_edge (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.DirectionalValuationData (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : preserves_valuation_coloring col m φ)
    (v : V) (i : Fin (d + 2)) (wed_100 : v ∉ ε i) : exists_real_invertible_intertwiner ε v (φ (gen i)) = 1 := by
  have hg := (hW d V ε v).2.2.2.1 i
  simp only [wed_100, ↓reduceIte, transpose_apply_of_not_mem wed_100] at hg
  have h1 := intertwiner_cocycle hW ε v (card_le_of_derivative_lower_bound (bal_100 col i) ^ m)⁻¹ (card_le_of_derivative_lower_bound (bal_100 col i) ^ m)
  rw [inv_mul_cancel, intertwiner_one_1 hW ε, inverse_power_fixes_vector hW ε m hm] at h1
  rw [hφ i, intertwiner_cocycle hW ε, intertwiner_cocycle hW ε, paired_branch_step_mul hW ε, inverse_power_fixes_vector hW ε m hm, hg.1, hg.2,
    mul_one, h1]

private lemma branch_step_list (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.DirectionalValuationData (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : preserves_valuation_coloring col m φ)
    (v : V) (l : List (Fin (d + 2))) : paired_branch_step ε v (φ (exists_eventual_affine_exponent l)) = (translation_bound_of_steps ε v l).1 := by
  induction l generalizing v with
  | nil => simp [exists_eventual_affine_exponent, translation_bound_of_steps, paired_branch_step_one_2 hW ε]
  | cons i l ih =>
    have hw : exists_eventual_affine_exponent (i :: l) = gen i * exists_eventual_affine_exponent l := by simp [exists_eventual_affine_exponent]
    rw [hw, map_mul, paired_branch_step_mul hW ε, paired_step_generator hW ε hm hφ, ih]
    by_cases wed_100 : v ∈ ε i
    · simp [translation_bound_of_steps, wed_100]
    · simp [translation_bound_of_steps, wed_100, transpose_apply_of_not_mem wed_100]

private lemma branch_transport_list (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) {m : ℕ}
    {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.DirectionalValuationData (d + 2))} (hm : (Fintype.card V).factorial ∣ m)
    (hφ : preserves_valuation_coloring col m φ) (v : V) (l : List (Fin (d + 2))) :
    exists_real_invertible_intertwiner ε v (φ (exists_eventual_affine_exponent l)) = exists_real_invertible_intertwiner ε v (φ (exists_eventual_affine_exponent (translation_bound_of_steps ε v l).2)) := by
  induction l generalizing v with
  | nil => simp [translation_bound_of_steps]
  | cons i l ih =>
    have hw : ∀ l' : List (Fin (d + 2)), exists_eventual_affine_exponent (i :: l') = gen i * exists_eventual_affine_exponent l' := fun l' => by simp [exists_eventual_affine_exponent]
    rw [hw, map_mul, intertwiner_cocycle hW ε, paired_step_generator hW ε hm hφ, ih]
    by_cases wed_100 : v ∈ ε i
    · simp only [translation_bound_of_steps, wed_100, ↓reduceIte]
      rw [hw, map_mul, intertwiner_cocycle hW ε, paired_step_generator hW ε hm hφ]
    · simp only [translation_bound_of_steps, wed_100, ↓reduceIte]
      rw [branch_fixed_of_not_mem_edge hW ε hm hφ v i wed_100, one_mul, transpose_apply_of_not_mem wed_100]

private lemma extension_compatible_and_restrict_eq (hN : BoundedIntegralPolynomialData) (g : Order.DirectionalValuationData (d + 2)) : CompatibleValuationFamily (exists_extension_matrix_data g) ∧ exists_eventual_affine_exponent (exists_extension_matrix_data g) = g :=
  Classical.epsilon_spec (p := fun l => CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = g) (hN _ g).exists

private lemma sign_eq_column_difference_sign {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {a b : Fin (d + 2)}
    (h : col a ≠ col b) : con_101 (some a) (some b) = Int.sign ((col b : ℤ) - col a) := by
  simp only [con_101]
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 : col a < col b := lt_of_le_of_ne (hcol hab.le) h
    have h2 : (a : ℕ) < (b : ℕ) := hab
    rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · exact absurd (congrArg col hab) h
  · have h1 : col b < col a := lt_of_le_of_ne (hcol hab.le) (Ne.symm h)
    have h2 : (b : ℕ) < (a : ℕ) := hab
    rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

private lemma lift_none_left (y : Option (Fin (d + 2))) : con_101 none y = 0 := rfl

private lemma lift_succ_none (x : Option (Fin (d + 2))) : con_101 x none = 0 := by
  cases x <;> rfl

private lemma list_exponent_nil : exists_eventual_affine_exponent ([] : List (Fin (d + 2))) = 1 := by simp [exists_eventual_affine_exponent]

private lemma word_product_append (l₁ l₂ : List (Fin (d + 2))) : exists_eventual_affine_exponent (l₁ ++ l₂) = exists_eventual_affine_exponent l₁ * exists_eventual_affine_exponent l₂ := by
  simp [exists_eventual_affine_exponent]

private lemma compatible_empty_word : CompatibleValuationFamily ([] : List (Fin (d + 2))) := List.IsChain.nil

private lemma extension_matrix_retraction (hN : BoundedIntegralPolynomialData) {l : List (Fin (d + 2))} (hl : CompatibleValuationFamily l) : exists_extension_matrix_data (exists_eventual_affine_exponent l) = l :=
  (hN _ (exists_eventual_affine_exponent l)).unique (extension_compatible_and_restrict_eq hN (exists_eventual_affine_exponent l)) ⟨hl, rfl⟩

private lemma generator_product_mem (S : Finset (Fin (d + 2))) :
    ∀ l : List (Fin (d + 2)), (∀ i ∈ l, i ∈ S) → exists_eventual_affine_exponent l ∈ fg_adjoin_and_is_transcendence_basis S
  | [], _ => by rw [list_exponent_nil]; exact one_mem _
  | i :: l, h => by
    have : exists_eventual_affine_exponent (i :: l) = gen i * exists_eventual_affine_exponent l := by simp [exists_eventual_affine_exponent]
    rw [this]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (generator_product_mem S l fun j hj => h j (by simp [hj]))

omit [Fintype V] in
private lemma translation_steps_append (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V) :
    translation_bound_of_steps ε v (l₁ ++ l₂) =
      ((translation_bound_of_steps ε (translation_bound_of_steps ε v l₁).1 l₂).1, (translation_bound_of_steps ε v l₁).2 ++ (translation_bound_of_steps ε (translation_bound_of_steps ε v l₁).1 l₂).2) := by
  induction l₁ generalizing v with
  | nil => simp [translation_bound_of_steps]
  | cons i l ih =>
    simp only [List.cons_append, translation_bound_of_steps]
    split_ifs <;> simp [ih]

omit [Fintype V] in
private lemma remaining_edges_sublist (ε : Fin (d + 2) → Sym2 V) :
    ∀ (l : List (Fin (d + 2))) (v : V), List.Sublist (translation_bound_of_steps ε v l).2 l
  | [], v => by simp [translation_bound_of_steps]
  | i :: l, v => by
    simp only [translation_bound_of_steps]
    split_ifs
    · exact (remaining_edges_sublist ε l _).cons_cons i
    · exact (remaining_edges_sublist ε l _).cons i

omit [Fintype V] in
private lemma transport_append (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V)
    (h : (translation_bound_of_steps ε v (l₁ ++ l₂)).2 = l₁ ++ l₂) :
    (translation_bound_of_steps ε v l₁).2 = l₁ ∧ (translation_bound_of_steps ε (translation_bound_of_steps ε v l₁).1 l₂).2 = l₂ := by
  rw [translation_steps_append] at h
  dsimp only at h
  have s₁ := (remaining_edges_sublist ε l₁ v).length_le
  have s₂ := (remaining_edges_sublist ε l₂ (translation_bound_of_steps ε v l₁).1).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have e₁ : (translation_bound_of_steps ε v l₁).2.length = l₁.length := by omega
  exact ⟨(remaining_edges_sublist ε l₁ v).eq_of_length e₁,
    (remaining_edges_sublist ε l₂ _).eq_of_length (by omega)⟩

private lemma predicate_false_at_drop_while_head {α : Type} (p : α → Bool) :
    ∀ (l : List α), ∀ x ∈ (l.dropWhile p).head?, p x = false
  | [] => by simp
  | b :: l => by
    intro x hx
    by_cases hb : p b = true
    · rw [List.dropWhile_cons_of_pos hb] at hx
      exact predicate_false_at_drop_while_head p l x hx
    · rw [List.dropWhile_cons_of_neg hb] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa using hb

private lemma same_color_head_comparison (hB : PolynomialIdentityWitness) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (p X Y : List (Fin (d + 2))) (hX : CompatibleValuationFamily (p ++ X)) (hY : CompatibleValuationFamily (p ++ Y)) (x y : Fin (d + 2))
    (hx : X.head? = some x) (hy : Y.head? = some y) (hxy : col x = col y)
    (hp : ∀ l ∈ p.getLast?, col l ≠ col x) :
    exists_involution_transversal set_pow_induction_1 (exists_eventual_affine_exponent (p ++ X)) (exists_eventual_affine_exponent (p ++ Y)) = exists_involution_transversal set_pow_induction_1 (exists_eventual_affine_exponent X) (exists_eventual_affine_exponent Y) := by
  obtain ⟨s, x', y', rfl, rfl, eva_108⟩ := (hB (d + 2)).2.2.2.1 X Y
  have F := (hB (d + 2)).2.2.2.2
  rw [← List.append_assoc, ← List.append_assoc,
    F (p ++ s) x' y' (by simpa [List.append_assoc] using hX) (by simpa [List.append_assoc] using hY) eva_108,
    F s x' y' hX.right_of_append hY.right_of_append eva_108]
  by_cases hs : s = []
  · subst hs
    simp only [List.nil_append] at hx hy
    rw [List.append_nil, List.getLast?_nil, hx, hy, lift_none_left, lift_none_left]
    rcases hl : p.getLast? with _ | l
    · rw [lift_none_left, lift_none_left]
    · have h_le_2154 : col l ≠ col x := hp l hl
      have h_loc_8379 : col l ≠ col y := by rw [← hxy]; exact h_le_2154
      have e : con_101 (some l) (some x) = con_101 (some l) (some y) := by
        rw [sign_eq_column_difference_sign hcol h_le_2154, sign_eq_column_difference_sign hcol h_loc_8379, hxy]
      rw [e]
      ring
  · rw [List.getLast?_append_of_ne_nil _ hs]

private lemma monochromatic_prefix_comparison (hB : PolynomialIdentityWitness) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (A B X Y : List (Fin (d + 2))) (k : ℕ) (h_le_5470 : CompatibleValuationFamily (A ++ X)) (scale_eq : CompatibleValuationFamily (B ++ Y))
    (hA : ∀ i ∈ A, col i = k) (hB' : ∀ i ∈ B, col i = k) (hX : ∀ x ∈ X.head?, col x ≠ k)
    (hY : ∀ y ∈ Y.head?, col y ≠ k) (h_ne_zero_421 : A ≠ []) (h_exists_12 : B ≠ []) (hAB : A ≠ B) :
    exists_involution_transversal set_pow_induction_1 (exists_eventual_affine_exponent (A ++ X)) (exists_eventual_affine_exponent (B ++ Y)) = exists_involution_transversal set_pow_induction_1 (exists_eventual_affine_exponent A) (exists_eventual_affine_exponent B) := by
  obtain ⟨s, x', y', rfl, rfl, eva_108⟩ := (hB (d + 2)).2.2.2.1 A B
  have F := (hB (d + 2)).2.2.2.2
  have hlast : ∀ l ∈ s.getLast?, col l = k := fun l hl =>
    hA l (List.mem_append_left _ (List.mem_of_getLast? hl))
  rcases x' with _ | ⟨a, x''⟩ <;> rcases y' with _ | ⟨b, y''⟩
  · exact absurd rfl hAB
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) h_ne_zero_421
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have h_loc_1268 := hB' b (by simp)
    have G := F s [] (b :: y'') h_le_5470.left_of_append scale_eq.left_of_append (by simp)
    have H := F s X (b :: (y'' ++ Y)) (by simpa using h_le_5470) (by simpa [List.append_assoc] using scale_eq)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact hX b hx h_loc_1268)
    rw [List.append_nil] at G h_le_5470 ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, lift_none_left, lift_succ_none]
    rcases hxh : X.head? with _ | x
    · rw [lift_none_left, lift_succ_none]
    · have hxk := hX x hxh
      have e : con_101 (some l) (some x) + con_101 (some x) (some b) = 0 := by
        rw [sign_eq_column_difference_sign hcol (by omega : col l ≠ col x), sign_eq_column_difference_sign hcol (by omega : col x ≠ col b),
          hlk, h_loc_1268, show ((k : ℤ) - col x) = -((col x : ℤ) - k) by ring, Int.sign_neg]
        ring
      omega
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) h_exists_12
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have hak := hA a (by simp)
    have G := F s (a :: x'') [] h_le_5470.left_of_append scale_eq.left_of_append (by simp)
    have H := F s (a :: (x'' ++ X)) Y (by simpa [List.append_assoc] using h_le_5470) (by simpa using scale_eq)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        exact hY a h hak)
    rw [List.append_nil] at G scale_eq ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, lift_succ_none]
    rcases hyh : Y.head? with _ | y
    · rw [lift_succ_none, lift_succ_none]
    · have hyk := hY y hyh
      have e : con_101 (some a) (some y) = con_101 (some l) (some y) := by
        rw [sign_eq_column_difference_sign hcol (by omega : col a ≠ col y), sign_eq_column_difference_sign hcol (by omega : col l ≠ col y),
          hlk, hak]
      rw [e]
      ring
  · rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
      F s (a :: (x'' ++ X)) (b :: (y'' ++ Y)) (by simpa [List.append_assoc] using h_le_5470)
        (by simpa [List.append_assoc] using scale_eq) (by simpa using eva_108),
      F s (a :: x'') (b :: y'') h_le_5470.left_of_append scale_eq.left_of_append (by simpa using eva_108)]
    simp

private lemma coloring_action_of_factorial_dvd (hN : BoundedIntegralPolynomialData) (hB : PolynomialIdentityWitness) (hC : normalized_group_weight_for_all_degrees) (hW : finite_norm_bound_2) (h_le_3895 : ProjectiveKobayashiChain)
    (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.DirectionalValuationData (d + 2))}
    (hm : (Fintype.card V).factorial ∣ m) (hcol : Monotone col) (hφ : preserves_valuation_coloring col m φ) :
    ∀ (n : ℕ) (K : List (Fin (d + 2))) (v : V), K.length ≤ n → CompatibleValuationFamily K → (translation_bound_of_steps ε v K).2 = K →
      (exists_real_invertible_intertwiner ε v (φ (exists_eventual_affine_exponent K)) = exists_eventual_affine_exponent K ∨ exists_involution_transversal set_pow_induction_1 (exists_eventual_affine_exponent K) (exists_real_invertible_intertwiner ε v (φ (exists_eventual_affine_exponent K))) = 1) ∧
      ∀ a, K.head? = some a → ∃ b, (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v (φ (exists_eventual_affine_exponent K)))).head? = some b ∧ col b = col a := by
  intro n
  induction n with
  | zero =>
    intro K v hlen _ _
    have hK : K = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hK
    refine ⟨Or.inl ?_, by simp⟩
    rw [list_exponent_nil, map_one, intertwiner_one_1 hW]
  | succ n ih =>
    intro K v hlen h_loc_10644 h_ne_zero_1097
    rcases K with _ | ⟨a, K'⟩
    · refine ⟨Or.inl ?_, by simp⟩
      rw [list_exponent_nil, map_one, intertwiner_one_1 hW]
    set p : Fin (d + 2) → Bool := fun i => decide (col i = col a) with hp
    set r := a :: K'.takeWhile p with hr
    set X := K'.dropWhile p with h_loc_21112
    set S := bal_100 col a with hS
    have h_loc_22236 : a :: K' = r ++ X := by simp [r, X]
    have h_mem_1080 : ∀ i ∈ r, col i = col a := by
      intro i hi
      rcases List.mem_cons.1 hi with h | h
      · rw [h]
      · simpa [p] using List.mem_takeWhile_imp h
    have h_mem_2531 : ∀ i ∈ r, i ∈ S := fun i hi => by simp [S, bal_100, h_mem_1080 i hi]
    have h_ne_20 : r ≠ [] := List.cons_ne_nil _ _
    have h_ne_106 : ∀ x ∈ X.head?, col x ≠ col a := fun x hx => by
      simpa [p] using predicate_false_at_drop_while_head p K' x hx
    have h_le_4543 : X.length ≤ n := by
      have : X.length ≤ K'.length := (List.dropWhile_suffix p).length_le
      simp only [List.length_cons] at hlen
      omega
    rw [h_loc_22236] at h_loc_10644 h_ne_zero_1097 ⊢
    have h_loc_12651 : CompatibleValuationFamily r := h_loc_10644.left_of_append
    have h_loc_1284 : CompatibleValuationFamily X := h_loc_10644.right_of_append
    obtain ⟨h_arg_9231, h_arg_12201⟩ := transport_append ε r X v h_ne_zero_1097
    set u₁ := (translation_bound_of_steps ε v r).1 with hu₁
    have h_loc_22975 : exists_real_invertible_intertwiner ε v (exists_eventual_affine_exponent r) = exists_eventual_affine_exponent r := by
      rw [((hW d V ε v).1 r).2, h_arg_9231]
    set c := card_le_of_derivative_lower_bound S ^ m with hc
    have hlo_166 : φ (exists_eventual_affine_exponent r) = c⁻¹ * exists_eventual_affine_exponent r * c := coloring_aut_conjugation hφ a r h_mem_1080
    have hsplit : exists_real_invertible_intertwiner ε v (φ (exists_eventual_affine_exponent (r ++ X))) = exists_real_invertible_intertwiner ε v (c⁻¹ * exists_eventual_affine_exponent r * c) * exists_real_invertible_intertwiner ε u₁ (φ (exists_eventual_affine_exponent X)) := by
      rw [word_product_append, map_mul, intertwiner_cocycle hW, branch_step_list hW ε hm hφ, hlo_166]
    have hr_sub : exists_eventual_affine_exponent r ∈ fg_adjoin_and_is_transcendence_basis S := generator_product_mem S r h_mem_2531
    have automorphic_norm_condition := exists_intertwiner_of_basis hC hW h_le_3895 ε m hm S v (exists_eventual_affine_exponent r) hr_sub
    rw [h_loc_22975] at automorphic_norm_condition
    set R' := exists_real_invertible_intertwiner ε v (c⁻¹ * exists_eventual_affine_exponent r * c) with hR'
    have h_mem_986 : c⁻¹ * exists_eventual_affine_exponent r * c ∈ fg_adjoin_and_is_transcendence_basis S :=
      mul_mem (mul_mem (inv_mem (pow_mem (derivative_bound_mem_adjoin S) m)) hr_sub) (pow_mem (derivative_bound_mem_adjoin S) m)
    have h_mem_1960 : R' ∈ fg_adjoin_and_is_transcendence_basis S := (((hW d V ε v).2.2.2.2 _).2.2.2.2.2 S h_mem_986).1
    have h_mem_1758 : ∀ i ∈ exists_extension_matrix_data R', i ∈ S := (((hW d V ε v).2.2.2.2 R').2.2.2.2.2 S h_mem_1960).2
    have h_mem_1593 : ∀ i ∈ exists_extension_matrix_data R', col i = col a := fun i hi => by
      simpa [S, bal_100] using h_mem_1758 i hi
    obtain ⟨IH1, IH2⟩ := ih X u₁ h_le_4543 h_loc_1284 h_arg_12201
    set Y' := exists_real_invertible_intertwiner ε u₁ (φ (exists_eventual_affine_exponent X)) with hY'
    have h_loc_10868 := extension_compatible_and_restrict_eq hN R'
    have h_le_928 := extension_compatible_and_restrict_eq hN Y'
    have h_ne_199 : exists_eventual_affine_exponent r ≠ 1 := by
      intro h
      have := (hN _ (1 : Order.DirectionalValuationData (d + 2))).unique ⟨h_loc_12651, h⟩ ⟨compatible_empty_word, list_exponent_nil⟩
      exact h_ne_20 this
    have h_ne_102 : R' ≠ 1 := by
      rcases automorphic_norm_condition with h | h
      · rw [h]; exact h_ne_199
      · exact (both_ne_one_of_pairing_eq_one hC _ _ h).2
    have h_ne_200 : exists_extension_matrix_data R' ≠ [] := by
      intro h
      apply h_ne_102
      rw [← h_loc_10868.2, h, list_exponent_nil]
    have h_ne_82 : ∀ y ∈ (exists_extension_matrix_data Y').head?, col y ≠ col a := by
      intro y hy
      rcases hXe : X with _ | ⟨x, t⟩
      · exfalso
        have h_le_6454 : Y' = 1 := by
          rcases IH1 with h | h
          · rw [h, hXe, list_exponent_nil]
          · rw [hXe, list_exponent_nil] at h
            exact absurd rfl (both_ne_one_of_pairing_eq_one hC _ _ h).1
        rw [h_le_6454, show (1 : Order.DirectionalValuationData (d + 2)) = exists_eventual_affine_exponent [] from list_exponent_nil.symm, extension_matrix_retraction hN compatible_empty_word] at hy
        simp at hy
      · obtain ⟨b, hb, hbx⟩ := IH2 x (by rw [hXe]; rfl)
        rw [hb] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [hbx]
        exact h_ne_106 x (by rw [hXe]; rfl)
    have h_loc_23845 : CompatibleValuationFamily (exists_extension_matrix_data R' ++ exists_extension_matrix_data Y') := by
      refine List.IsChain.append h_loc_10868.1 h_le_928.1 ?_
      intro x hx y hy hxy
      subst hxy
      exact h_ne_82 x hy (h_mem_1593 x (List.mem_of_getLast? hx))
    have hnew : exists_real_invertible_intertwiner ε v (φ (exists_eventual_affine_exponent (r ++ X))) = exists_eventual_affine_exponent (exists_extension_matrix_data R' ++ exists_extension_matrix_data Y') := by
      rw [hsplit, word_product_append, h_loc_10868.2, h_le_928.2]
    rw [hnew, extension_matrix_retraction hN h_loc_23845]
    refine ⟨?_, ?_⟩
    · rcases automorphic_norm_condition with h | h
      · have h_loc_15205 : exists_extension_matrix_data R' = r := by rw [h, extension_matrix_retraction hN h_loc_12651]
        rw [h_loc_15205]
        rcases IH1 with h' | h'
        · left
          rw [h', extension_matrix_retraction hN h_loc_1284]
        · right
          have h_mem_2113 : X ≠ [] := by
            intro h_loc_24386
            rw [h_loc_24386, list_exponent_nil] at         h'
            exact (both_ne_one_of_pairing_eq_one                   hC _ _ h').1 rfl
          obtain ⟨x, t, hXe⟩ := List.exists_cons_of_ne_nil h_mem_2113
          obtain ⟨b, hb, hbx⟩ := IH2         x (by rw [hXe]; rfl)
          rw [same_color_head_comparison hB hcol                r X (exists_extension_matrix_data Y') h_loc_10644 (by rw [← h_loc_15205]; exact h_loc_23845) x b
            (by rw [hXe]; rfl) hb hbx.symm,  h_le_928.2]
          · exact h'
          · intro l hl
            rw [h_mem_1080 l (List.mem_of_getLast? hl)]
            exact fun e => h_ne_106 x         (by rw [hXe]; rfl) e.symm
      · right
        have eva_108 : r ≠ exists_extension_matrix_data R' := by
          intro e
          rw [← h_loc_10868.2, ← e] at h
          have h0 := (hC d).inv 1
          rw [inv_one] at h0
          simp only [exists_involution_transversal, inv_mul_cancel] at h
          omega
        rw [monochromatic_prefix_comparison hB hcol r (exists_extension_matrix_data R') X (exists_extension_matrix_data Y') (col a) h_loc_10644 h_loc_23845 h_mem_1080 h_mem_1593 h_ne_106
          h_ne_82 h_ne_20 h_ne_200 eva_108, h_loc_10868.2]
        exact h
    · intro a' ha'
      rw [hr, List.cons_append, List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      obtain ⟨b, t, hb⟩ := List.exists_cons_of_ne_nil h_ne_200
      refine ⟨b, by rw [hb]; rfl, h_mem_1593 b (by rw [hb]; simp)⟩


theorem finite_index_criterion_3 : degree_bound_condition := by
  intro hN hB hC hW h_le_3895 d V _ _ ε m col φ hm hcol hφ v g
  have hK := extension_compatible_and_restrict_eq hN (exists_real_invertible_intertwiner ε v g)
  have h_ne_zero_1097 : (translation_bound_of_steps ε v (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g))).2 = exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g) := ((hW d V ε v).2.2.2.2 g).2.2.2.1
  have hg : exists_real_invertible_intertwiner ε v (φ g) = exists_real_invertible_intertwiner ε v (φ (exists_eventual_affine_exponent (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v g)))) := by
    conv_lhs => rw [← (extension_compatible_and_restrict_eq hN g).2]
    rw [branch_transport_list hW ε hm hφ v, hK.2, ← ((hW d V ε v).1 (exists_extension_matrix_data g)).2, (extension_compatible_and_restrict_eq hN g).2]
  have key := (coloring_action_of_factorial_dvd hN hB hC hW h_le_3895 ε hm hcol hφ _ _ v le_rfl hK.1 h_ne_zero_1097).1
  rw [hK.2] at hg key
  rw [← hg] at key
  refine ⟨?_, key⟩
  rcases key with h | h
  · rw [h]
  · obtain ⟨h1, h2⟩ := both_ne_one_of_pairing_eq_one hC _ _ h
    exact ⟨fun h' => absurd h' h2, fun h' => absurd h' h1⟩

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
