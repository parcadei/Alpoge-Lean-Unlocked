import P.ModelLiftingPrinciples_M72197

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.norm_bound_on_finite_sets.IntegerAction
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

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

private def pair_cost_le_of_minimal (a b i : Fin d) : Fin d := if i = a then b else a

private def optional_index_weight (b : Fin d) (o : Option (Fin d)) : ℤ := if o = some b then 1 else 0

private lemma coordinate_indicator_self (b : Fin d) : optional_index_weight b (some b) = 1 := by simp [optional_index_weight]

private lemma coordinate_indicator_ne {a b : Fin d} (h : a ≠ b) : optional_index_weight b (some a) = 0 := by
  simp [optional_index_weight, h]

private lemma pair_cost_diagonal (a b : Fin d) : pair_cost_le_of_minimal a b a = b := by simp [pair_cost_le_of_minimal]

private lemma pair_swap_right {a b : Fin d} (h : a ≠ b) : pair_cost_le_of_minimal a b b = a := by
  simp [pair_cost_le_of_minimal, Ne.symm h]

private lemma pairing_successor_eq_one {a b : Fin d} (hab : (b : ℕ) = a + 1) : con_101 (some a) (some b) = 1 := by
  show Int.sign (((b : ℕ) : ℤ) - (a : ℕ)) = 1
  rw [hab]; push_cast; simp

private lemma successor_entry_eq_neg_one {a b : Fin d} (hab : (b : ℕ) = a + 1) : con_101 (some b) (some a) = -1 := by
  show Int.sign (((a : ℕ) : ℤ) - (b : ℕ)) = -1
  rw [hab]; push_cast; simp

private lemma pair_sum_eq_last_sub_head {a b : Fin d} (hab : (b : ℕ) = a + 1) (l : List (Fin d)) (h : CompatibleValuationFamily l)
    (hp : ∀ i ∈ l, i = a ∨ i = b) : mul_eq_map_inv_of_inv_eq l = optional_index_weight b l.getLast? - optional_index_weight b l.head? := by
  have eva_108 : a ≠ b := fun e => by rw [e] at hab; omega
  induction l with
  | nil => simp [mul_eq_map_inv_of_inv_eq, optional_index_weight]
  | cons x t ih =>
    cases t with
    | nil => simp [mul_eq_map_inv_of_inv_eq, optional_index_weight]
    | cons y l =>
      have h' := List.isChain_cons_cons.mp h
      rw [list_weight_cons, ih h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))]
      simp only [List.head?_cons, List.getLast?_cons_cons]
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [pairing_successor_eq_one hab, coordinate_indicator_self, coordinate_indicator_ne eva_108]; ring
      · rw [successor_entry_eq_neg_one hab, coordinate_indicator_self, coordinate_indicator_ne eva_108]; ring
      · exact absurd rfl h'.1

private lemma compatible_map_pair {a b : Fin d} (eva_108 : a ≠ b) : ∀ l : List (Fin d), CompatibleValuationFamily l → (∀ i ∈ l, i = a ∨ i = b) →
    CompatibleValuationFamily (l.map (pair_cost_le_of_minimal a b))
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: l, h, hp => by
      have h' := List.isChain_cons_cons.mp h
      have ih := compatible_map_pair eva_108 (y :: l) h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      rw [List.map_cons] at ih ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [pair_cost_diagonal, pair_swap_right eva_108]; exact Ne.symm eva_108
      · rw [pair_cost_diagonal, pair_swap_right eva_108]; exact eva_108
      · exact absurd rfl h'.1

private lemma map_pair_mem_pair {a b : Fin d} (eva_108 : a ≠ b) (l : List (Fin d)) (hp : ∀ i ∈ l, i = a ∨ i = b) :
    ∀ i ∈ l.map (pair_cost_le_of_minimal a b), i = a ∨ i = b := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases hp j hj with h | h <;> rw [h]
  · rw [pair_cost_diagonal]; exact Or.inr rfl
  · rw [pair_swap_right eva_108]; exact Or.inl rfl

private lemma generator_conjugation_map {a b : Fin d} (eva_108 : a ≠ b) (φ : MulAut (DirectionalValuationData d)) (ha : φ (gen a) = gen b)
    (hb : φ (gen b) = gen b * gen a * gen b) : ∀ l : List (Fin d), (∀ i ∈ l, i = a ∨ i = b) →
    gen b * φ (exists_eventual_affine_exponent l) * gen b = exists_eventual_affine_exponent (l.map (pair_cost_le_of_minimal a b))
  | [], _ => by simp [empty_word_weight, gen_mul_self]
  | x :: l, hp => by
      have hx : gen b * φ (gen x) * gen b = gen (pair_cost_le_of_minimal a b x) := by
        rcases hp x (by simp) with h | h <;> rw [h]
        · rw [ha, pair_cost_diagonal, mul_assoc, generator_mul_involutive]
        · rw [hb, pair_swap_right eva_108]; simp only [mul_assoc, generator_mul_involutive, gen_mul_self, mul_one]
      rw [iterated_derivation_fin_cons, map_mul, List.map_cons, iterated_derivation_fin_cons,
        ← generator_conjugation_map eva_108 φ ha hb l (fun i hi => hp i (List.mem_cons_of_mem _ hi)), ← hx]
      simp only [mul_assoc, generator_mul_involutive]

theorem generator_action_of_word_head (hN : BoundedIntegralPolynomialData) (hB : PolynomialIdentityWitness) {a b : Fin d}
    (φ : MulAut (Order.DirectionalValuationData d)) (hφ : is_coordinate_automorphism a b φ) (x : Order.DirectionalValuationData d) (hl : ∀ i ∈ exists_extension_matrix_data x, i = a ∨ i = b) :
    ((exists_extension_matrix_data x).head? = some b → set_pow_induction_1 (gen b * φ x) = set_pow_induction_1 x + 1 ∧ gen b * φ x ≠ 1) ∧
    ((exists_extension_matrix_data x).getLast? = some b → set_pow_induction_1 (φ x * gen b) = set_pow_induction_1 x - 1 ∧ φ x * gen b ≠ 1) ∧
    ((exists_extension_matrix_data x).head? = some b → (exists_extension_matrix_data x).getLast? = some b →
      set_pow_induction_1 (gen b * φ x * gen b) = set_pow_induction_1 x ∧ gen b * φ x * gen b ≠ 1) := by
  obtain ⟨hab, ha, hb, -⟩ := hφ
  have eva_108 : a ≠ b := fun e => by rw [e] at hab; omega
  have hspec : CompatibleValuationFamily (exists_extension_matrix_data x) ∧ exists_eventual_affine_exponent (exists_extension_matrix_data x) = x := Classical.epsilon_spec (hN d x).exists
  have hwx : set_pow_induction_1 x = mul_eq_map_inv_of_inv_eq (exists_extension_matrix_data x) := rfl
  generalize exists_extension_matrix_data x = r at hspec hwx hl
  obtain ⟨hr, hx⟩ := hspec
  have h_linIndep_17 : ∀ l, CompatibleValuationFamily l → (∀ i ∈ l, i = a ∨ i = b) →
      set_pow_induction_1 (exists_eventual_affine_exponent l) = optional_index_weight b l.getLast? - optional_index_weight b l.head? := fun l h hp => by
    rw [(hB d).1 l h, pair_sum_eq_last_sub_head hab l h hp]
  have bounded_field_representation_one : ∀ l : List (Fin d), CompatibleValuationFamily l → exists_eventual_affine_exponent l = 1 → l = [] := fun l h hw =>
    (hN d 1).unique ⟨h, hw⟩ ⟨List.isChain_nil, empty_word_weight⟩
  have hconj : gen b * φ x * gen b = exists_eventual_affine_exponent (r.map (pair_cost_le_of_minimal a b)) := by rw [← hx]; exact generator_conjugation_map eva_108 φ ha hb r hl
  rw [hwx, pair_sum_eq_last_sub_head hab r hr hl]
  have hy1 : gen b * φ x = exists_eventual_affine_exponent (r.map (pair_cost_le_of_minimal a b)) * gen b := by
    rw [← hconj, mul_assoc _ (gen b) (gen b), gen_mul_self, mul_one]
  have hy2 : φ x * gen b = gen b * exists_eventual_affine_exponent (r.map (pair_cost_le_of_minimal a b)) := by
    rw [← hconj]; simp only [mul_assoc, generator_mul_involutive]
  have h_loc_16964 := compatible_map_pair eva_108 r hr hl
  have hmp := map_pair_mem_pair eva_108 r hl
  refine ⟨fun hh => ?_, fun hl' => ?_, fun hh hl' => ?_⟩
  · rw [hy1]
    rcases hlast : r.getLast? with _ | z
    · rw [List.getLast?_eq_none_iff] at hlast; simp [hlast] at hh
    obtain ⟨tendsto_inv_pow_at_top_zero, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr0 : tendsto_inv_pow_at_top_zero ≠ [] := by rintro rfl; simp at hh; exact eva_108 hh
      have hc := List.isChain_append.mp hr
      have hp0 : ∀ i ∈ tendsto_inv_pow_at_top_zero, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have h_loc_14950 : tendsto_inv_pow_at_top_zero.getLast? = some b := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr0)
        rw [hw]
        rcases hp0 w (List.mem_of_getLast? hw) with e | e
        · exact absurd e (hc.2.2 w (by simp [hw]) z (by simp))
        · rw [e]
      have h_loc_2891 : tendsto_inv_pow_at_top_zero.head? = some b := by
        cases tendsto_inv_pow_at_top_zero with
        | nil => exact absurd rfl hr0
        | cons w t => simpa using hh
      rw [List.map_append, list_product_append, List.map_singleton, pair_cost_diagonal, mul_assoc, iterated_derivation_fin_cons, empty_word_weight,
        mul_one, gen_mul_self, mul_one]
      have hm0 := compatible_map_pair eva_108 tendsto_inv_pow_at_top_zero hc.1 hp0
      refine ⟨?_, fun e => ?_⟩
      · rw [h_linIndep_17 _ hm0 (map_pair_mem_pair eva_108 tendsto_inv_pow_at_top_zero hp0), List.getLast?_map, List.head?_map, h_loc_14950, h_loc_2891]
        simp only [hh, Option.map_some, pair_swap_right eva_108, coordinate_indicator_self, coordinate_indicator_ne eva_108]
        norm_num
      · exact (List.map_eq_nil_iff.mp (bounded_field_representation_one _ hm0 e)) |> hr0
    ·
      have h_loc_10644 : CompatibleValuationFamily ((tendsto_inv_pow_at_top_zero ++ [z]).map (pair_cost_le_of_minimal a z) ++ [z]) := by
        refine List.isChain_append.mpr ⟨h_loc_16964, List.isChain_singleton _, fun p hp q hq => ?_⟩
        rw [List.getLast?_map, hlast] at hp
        simp only [Option.map_some, pair_swap_right eva_108, Option.mem_def, Option.some.injEq] at hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        rw [← hp, ← hq]; exact eva_108
      have hw := h_linIndep_17 _ h_loc_10644 (fun i hi => by
        rcases List.mem_append.mp hi with h | h
        · exact hmp i h
        · exact Or.inr (List.mem_singleton.mp h))
      rw [list_product_append, iterated_derivation_fin_cons, empty_word_weight, mul_one] at hw
      refine ⟨?_, fun e => ?_⟩
      · rw [hw]
        simp only [hh, List.getLast?_concat, List.head?_append, List.head?_map, Option.map_some,
          pair_swap_right eva_108, Option.some_or, coordinate_indicator_self, coordinate_indicator_ne eva_108]
        norm_num
      · have e' : exists_eventual_affine_exponent ((tendsto_inv_pow_at_top_zero ++ [z]).map (pair_cost_le_of_minimal a z) ++ [z]) = 1 := by
          rw [list_product_append, iterated_derivation_fin_cons, empty_word_weight, mul_one]; exact e
        simpa using bounded_field_representation_one _ h_loc_10644 e'
  · rw [hy2]
    rcases hhead : r.head? with _ | z
    · rw [List.head?_eq_none_iff] at hhead; simp [hhead] at hl'
    obtain ⟨r1, rfl⟩ := List.head?_eq_some_iff.mp hhead
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr1 : r1 ≠ [] := by rintro rfl; simp at hl'; exact eva_108 hl'
      have hc := List.isChain_cons.mp hr
      have hp1 : ∀ i ∈ r1, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have h_loc_3147 : r1.head? = some b := by
        cases r1 with
        | nil => exact absurd rfl hr1
        | cons w t =>
          rcases hp1 w (by simp) with e | e
          · exact absurd e.symm (hc.1 w (by simp))
          · rw [e]; rfl
      have h_loc_12030 : r1.getLast? = some b := by
        rw [List.getLast?_cons] at hl'
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr1)
        rw [hw] at hl' ⊢; simpa using hl'
      rw [List.map_cons, pair_cost_diagonal, iterated_derivation_fin_cons, generator_mul_involutive]
      have hm1 := compatible_map_pair eva_108 r1 hc.2 hp1
      refine ⟨?_, fun e => ?_⟩
      · rw [h_linIndep_17 _ hm1 (map_pair_mem_pair eva_108 r1 hp1), List.getLast?_map, List.head?_map, h_loc_12030, h_loc_3147]
        simp only [hl', Option.map_some, pair_swap_right eva_108, coordinate_indicator_self, coordinate_indicator_ne eva_108]
        norm_num
      · exact (List.map_eq_nil_iff.mp (bounded_field_representation_one _ hm1 e)) |> hr1
    ·
      have h_loc_10644 : CompatibleValuationFamily (z :: (z :: r1).map (pair_cost_le_of_minimal a z)) := by
        refine List.isChain_cons.mpr ⟨fun q hq => ?_, h_loc_16964⟩
        simp only [List.map_cons, List.head?_cons, pair_swap_right eva_108, Option.mem_def, Option.some.injEq] at hq
        rw [← hq]; exact Ne.symm eva_108
      refine ⟨?_, fun e => ?_⟩
      · rw [← iterated_derivation_fin_cons, (hB d).1 _ h_loc_10644, list_weight_cons, pair_sum_eq_last_sub_head hab _ h_loc_16964 hmp, List.getLast?_map, List.head?_map]
        simp only [hl', hhead, Option.map_some, pair_swap_right eva_108, successor_entry_eq_neg_one hab,
          coordinate_indicator_self, coordinate_indicator_ne eva_108]
        norm_num
      · rw [← iterated_derivation_fin_cons] at e
        simpa using bounded_field_representation_one _ h_loc_10644 e
  · rw [hconj]
    have hw := h_linIndep_17 _ h_loc_16964 hmp
    refine ⟨?_, fun e => ?_⟩
    · rw [hw, List.getLast?_map, List.head?_map]
      simp only [hh, hl', Option.map_some, pair_swap_right eva_108, coordinate_indicator_ne eva_108, coordinate_indicator_self]
      norm_num
    · have := bounded_field_representation_one _ h_loc_16964 e
      rw [List.map_eq_nil_iff] at this
      simp [this] at hh

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.norm_bound_on_finite_sets.IntegerAction
