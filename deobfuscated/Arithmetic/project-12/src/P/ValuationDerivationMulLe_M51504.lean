import P.FieldValuedPoint_M60413

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

theorem weight_le_of_valuation_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b ≤ sum_109 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem eq_of_coordinates_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : eta_100 a = eta_100 b) (h' : sum_109 a = sum_109 b) : a = b :=
  le_antisymm ((weight_le_of_valuation_le ha hb).2 (.inr ⟨h, h'.ge⟩)) ((weight_le_of_valuation_le hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem lt_iff_lex_of_ne_zero {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b < sum_109 a) := by
  rw [← not_le, weight_le_of_valuation_le hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (eta_100 a) (eta_100 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem val_131 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, eta_100, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem mul_103 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, sum_109, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem multiplier_one : eta_100 1 = 0 := by have := val_131 one_ne_zero one_ne_zero; simp at this; exact this
theorem order_one_of_is_big_o : sum_109 1 = 0 := by have := mul_103 one_ne_zero one_ne_zero; simp at this; exact this
theorem matrix_bounds_of_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [multiplier_one]
  | succ n h => rw [pow_succ, val_131 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem sum_compl_coordinates_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n h => rw [pow_succ, mul_103 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem exists_value_weight_order_zero (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ eta_100 Y = r ∧ sum_109 Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by simp [eta_100], by simp [sum_109]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem bounded_multi_indices_finite (N : ℕ) (L : List F) : (bounded_multi_indices N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem mem_generated_set_of_mem_list {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem quotient_mem_bounded_indices {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) :
    a / b ∈ bounded_multi_indices N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem finite_adapted_coordinates (u : Fin 4 → F) : (exists_valuation_adapted_coordinates u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <| by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem coordinate_mem_relation_space (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ exists_finite_bihomogeneous_relations D δ u := by
  unfold exists_finite_bihomogeneous_relations
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem valuation_exponent_eq_of_agree {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v : Valuation F Γ}
    (h : ∀ g ∈ valuation_monomial_lt_comparison D δ u, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : valuation_pow_degree_le_of_total_degree_le w u i = valuation_pow_degree_le_of_total_degree_le v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have wed_100 : n746359 v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j))
    have h1 := (h _ (quotient_mem_bounded_indices (by norm_num) (coordinate_mem_relation_space D δ u k) (coordinate_mem_relation_space D δ u j) (hu j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2 (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (mem_generated_set_of_mem_list (by norm_num) (coordinate_mem_relation_space D δ u k))).1
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [wed_100, show n746359 w u = w (u j) from hj, e, e]

end w_arith.LevelSeven_1
