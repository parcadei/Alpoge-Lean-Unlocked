import P.EffectiveForm_M76620

namespace ind_102.FieldCoordinates

open val_166 Polynomial

theorem list_sum_map_range {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

noncomputable def ev (f : List Alg_100) (z : Alg_100) : Alg_100 :=
  ((List.range f.length).map fun i => f.getD i 0 * z ^ i).sum

noncomputable def cont_diff_and_polynomial_of_linear_generators {R : Type} [Semiring R] (f : List R) : R[X] :=
  ∑ i ∈ Finset.range f.length, monomial i (f.getD i 0)

theorem coeff_truncated_bivariate {R : Type} [Semiring R] (f : List R) (i : ℕ) : (cont_diff_and_polynomial_of_linear_generators f).coeff i = f.getD i 0 := by
  simp only [cont_diff_and_polynomial_of_linear_generators, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]

theorem list_polynomial_degree_bound {R : Type} [Semiring R] (f : List R) : (cont_diff_and_polynomial_of_linear_generators f).natDegree ≤ f.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [coeff_truncated_bivariate, List.getD_eq_default _ _ (by omega)]

theorem ne_zero_of_norm_le_mul {R : Type} [Semiring R] {f : List R} : cont_diff_and_polynomial_of_linear_generators f ≠ 0 ↔ ∃ a ∈ f, a ≠ 0 := by
  rw [← not_iff_not, not_not]
  push Not
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ 0 hi, ← coeff_truncated_bivariate, h, coeff_zero]
  · intro h
    ext i
    rw [coeff_truncated_bivariate, coeff_zero]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]

theorem bivariate_eval_sum (f : List Alg_100) (z : Alg_100) : (cont_diff_and_polynomial_of_linear_generators f).eval z = ev f z := by
  simp only [cont_diff_and_polynomial_of_linear_generators, ev, eval_finsetSum, eval_monomial, list_sum_map_range]

theorem eval_prod_linear_factors (c : Alg_100) (L : List Alg_100) (z : Alg_100) :
    (C c * (L.map fun w => X - C w).prod).eval z = c * (L.map fun w => z - w).prod := by
  simp [eval_list_prod, Function.comp_def]

theorem mem_iff_eval_prod_eq_zero {f L : List Alg_100} {c : Alg_100} (hc : c ≠ 0) (hL : L.length ≤ f.length)
    (h : ∀ i ∈ List.range (f.length + 1), ev f i = c * (L.map fun w => (i : Alg_100) - w).prod)
    (z : Alg_100) : z ∈ L ↔ ev f z = 0 := by
  have hd : (C c * (L.map fun w => X - C w).prod).natDegree ≤ f.length := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans (le_trans ?_ hL))
    simp [Function.comp_def]
  have : cont_diff_and_polynomial_of_linear_generators f = C c * (L.map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (f.length + 1))
      (v := fun i : ℕ => (i : Alg_100)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (cont_diff_and_polynomial_of_linear_generators f) (C c * (L.map fun w => X - C w).prod)
      have := list_polynomial_degree_bound f
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [bivariate_eval_sum, eval_prod_linear_factors]
      exact h i (by simpa using hi)
  rw [← bivariate_eval_sum, this, eval_prod_linear_factors]
  simp only [mul_eq_zero, hc, false_or, List.prod_eq_zero_iff, List.mem_map, sub_eq_zero]
  simp

theorem exists_nonzero_homogeneous_auxiliary {f : List Alg_100} (hf : ∃ a ∈ f, a ≠ 0) : ∃ x : Alg_100 × List Alg_100, x.1 ≠ 0 ∧
    x.2.length ≤ f.length ∧
    ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : Alg_100) - w).prod := by
  have h0 := ne_zero_of_norm_le_mul.2 hf
  refine ⟨((cont_diff_and_polynomial_of_linear_generators f).leadingCoeff, (cont_diff_and_polynomial_of_linear_generators f).roots.toList), leadingCoeff_ne_zero.2 h0, ?_, fun i _ => ?_⟩
  · have := card_roots' (cont_diff_and_polynomial_of_linear_generators f)
    have := list_polynomial_degree_bound f
    simp only [Multiset.length_toList]
    omega
  · rw [← bivariate_eval_sum, (IsAlgClosed.splits (cont_diff_and_polynomial_of_linear_generators f)).eval_eq_prod_roots]
    simp

variable [Primcodable Alg_100]

@[fun_prop] theorem map_witt_eval_1 [ComputableAlgebraicArithmetic] {A : Type} [Primcodable A] {f : A → List Alg_100} {z : A → Alg_100}
    (hf : Computable f) (hz : Computable z) : Computable fun a => ev (f a) (z a) := by
  unfold ev
  fun_prop

theorem computable_polynomial_roots [ComputableAlgebraicArithmetic] : ∃ R : List Alg_100 → List Alg_100, Computable R ∧
    ∀ f, (∃ a ∈ f, a ≠ 0) → ∀ z, z ∈ R f ↔ ev f z = 0 := by
  obtain ⟨F, h1, h2⟩ := matrix_span_of_local_relations (r := fun (f : List Alg_100) (x : Alg_100 × List Alg_100) =>
      (∃ a ∈ f, a ≠ 0) → x.1 ≠ 0 ∧ x.2.length ≤ f.length ∧
      ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : Alg_100) - w).prod)
    (computable_pred_imp (computable_pred_exists_mem_list (r := fun _ (a : Alg_100) => a ≠ 0) (computable_pred_eq (by fun_prop) (by fun_prop)).not (by fun_prop))
      (eventually_mono (computable_pred_eq (by fun_prop) (by fun_prop)).not (eventually_mono (pow_le_restrict_scalars (by fun_prop) (by fun_prop))
        (computable_pred_forall_mem_list (r := fun (y : List Alg_100 × Alg_100 × List Alg_100) (i : ℕ) =>
            ev y.1 i = y.2.1 * (y.2.2.map fun w => (i : Alg_100) - w).prod)
          (computable_pred_eq (by fun_prop) (by fun_prop)) (exists_preimage_of_polynomial_relation (f := fun y : List Alg_100 × Alg_100 × List Alg_100 => y.1.length + 1) (by fun_prop))))))
    fun f => by
      by_cases hf : ∃ a ∈ f, a ≠ 0
      · obtain ⟨x, hx⟩ := exists_nonzero_homogeneous_auxiliary hf
        exact ⟨x, fun _ => hx⟩
      · exact ⟨(0, []), fun h => (hf h).elim⟩
  exact ⟨fun f => (F f).2, by fun_prop, fun f hf =>
    mem_iff_eval_prod_eq_zero (h2 f hf).1 (h2 f hf).2.1 (h2 f hf).2.2⟩

omit [Primcodable Alg_100] in
theorem eval_bivariate_box_sum (f : List ℤ) (z : Alg_100) : aeval z (cont_diff_and_polynomial_of_linear_generators f) = ev (f.map fun a : ℤ => (a : Alg_100)) z := by
  simp only [cont_diff_and_polynomial_of_linear_generators, ev, map_sum, aeval_monomial, list_sum_map_range, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp [this]

omit [Primcodable Alg_100] in
theorem exists_integer_polynomial_root {b : ℕ} {z : Alg_100} : z ∈ bounded_embedding_set b ↔ ∃ f ∈ lists_of_length_1 (IntegralFieldRealization.computable_realization_comp b) (b + 1),
    (∃ a ∈ f, a ≠ 0) ∧ ev (f.map fun a : ℤ => (a : Alg_100)) z = 0 := by
  constructor
  · rintro ⟨g, h0, h1, h2, h3⟩
    have hg : cont_diff_and_polynomial_of_linear_generators ((List.range (b + 1)).map g.coeff) = g := by
      ext i
      rw [coeff_truncated_bivariate]
      by_cases hi : i < b + 1
      · simp [hi]
      · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨(List.range (b + 1)).map g.coeff, mem_lists_of_length_1.2 ⟨by simp, ?_⟩,
      ne_zero_of_norm_le_mul.1 (by rwa [hg]), by rw [← eval_bivariate_box_sum, hg, h3]⟩
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact IntegralFieldRealization.mem_realization_iff_nat_abs_le.2 (h2 i)
  · rintro ⟨f, hf, h0, h3⟩
    obtain ⟨h1, h2⟩ := mem_lists_of_length_1.1 hf
    refine ⟨cont_diff_and_polynomial_of_linear_generators f, ne_zero_of_norm_le_mul.2 h0, (list_polynomial_degree_bound f).trans (by omega), fun i => ?_,
      by rw [eval_bivariate_box_sum, h3]⟩
    rw [coeff_truncated_bivariate]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact IntegralFieldRealization.mem_realization_iff_nat_abs_le.1 (h2 _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
      simp

omit [Primcodable Alg_100] in
theorem exi_117 (z : Alg_100) : ∃ b, z ∈ bounded_embedding_set b := by
  have h : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Alg_100).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨g.natDegree + ∑ i ∈ g.support, (g.coeff i).natAbs, g, h0, by omega, fun i => ?_, h1⟩
  by_cases hi : i ∈ g.support
  · exact (Finset.single_le_sum (f := fun i => (g.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
      hi).trans (Nat.le_add_left _ _)
  · simp [notMem_support_iff.1 hi]

omit [Primcodable Alg_100] in
theorem exists_common_embedding_bound (xs : List Alg_100) : ∃ b, ∀ z ∈ xs, z ∈ bounded_embedding_set b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := exi_117 x
    refine ⟨max b b', fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact bounded_embedding_set_mono (le_max_right _ _) hb'
    · exact bounded_embedding_set_mono (le_max_left _ _) (hb z hz)

omit [Primcodable Alg_100] in
theorem map_eq_iff_fixed (g : Alg_100 → Alg_100) (fixed xs distinguished_filtration : List Alg_100) :
    (fixed ++ xs).map g = fixed ++ distinguished_filtration ↔ (∀ z ∈ fixed, g z = z) ∧ xs.map g = distinguished_filtration := by
  rw [List.map_append]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨by simpa using (List.map_inj_left (g := id)).1 (by simpa using h1), h2⟩
  · rintro ⟨h1, rfl⟩
    rw [(List.map_inj_left (g := id)).2 h1, List.map_id]

omit [Primcodable Alg_100] in
theorem mem_gen_iff_fixed {α z : Alg_100} : z ∈ gen α ↔ ∀ g : RingAut Alg_100, g α = α → g z = z := by
  refine ⟨fun h g hg => mem_generator_stabilizer_iff.2 hg z h, fun h => ?_⟩
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  rw [← InfiniteGalois.fixedField_fixingSubgroup (gen α), IntermediateField.mem_fixedField_iff]
  intro g hg
  exact h g.toRingEquiv ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg α
    (IntermediateField.mem_adjoin_simple_self ℚ α))

end ind_102.FieldCoordinates
