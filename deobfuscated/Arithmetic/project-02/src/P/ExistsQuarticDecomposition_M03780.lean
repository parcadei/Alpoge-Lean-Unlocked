import P.OrderedRootData_M33554
noncomputable section
namespace w_arith.EffectiveForm_1
namespace MultivariateRelations
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable

theorem interleave_even_1 (x z : ℕ → ℂ) (k : ℕ) : exists_iterate_close_to_constant x z (2 * k) = x k := by
  have h : 2 * k % 2 = 0 := by omega
  unfold exists_iterate_close_to_constant; simp only [h, ite_true]; congr 1; omega

theorem interleave_odd (x z : ℕ → ℂ) (k : ℕ) : exists_iterate_close_to_constant x z (2 * k + 1) = z k := by
  have h : ¬(2 * k + 1) % 2 = 0 := by omega
  unfold exists_iterate_close_to_constant; simp only [h, ite_false]; congr 1; omega

theorem interleave_even_odd_1 (w : ℕ → ℂ) (j : ℕ) : exists_iterate_close_to_constant (fun i => w (2 * i)) (fun i => w (2 * i + 1)) j = w j := by
  by_cases h : j % 2 = 0
  · unfold exists_iterate_close_to_constant; simp only [h, ite_true]; congr 1; omega
  · unfold exists_iterate_close_to_constant; simp only [h, ite_false]; congr 1; omega

theorem computable_relation_congr {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (h : uniform_padic_predicate R)
    (e : ∀ a x, S a x ↔ R a x) : uniform_padic_predicate S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem search_scale_predicate : uniform_padic_predicate fun (E : List Sea_100) x => siegel_scale_estimate E x :=
  ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩

theorem computable_negation_of_scale_test (C : vanishing_relation_or_matrix_point_bound) :
    ∃ N : List Sea_100 → List Sea_100, Computable N ∧ ∀ E x, ¬siegel_scale_estimate E x ↔ siegel_scale_estimate (N E) x := by
  obtain ⟨N, hN, h⟩ := C (List Sea_100) (fun E x => siegel_scale_estimate E x) search_scale_predicate
  exact ⟨N, hN, h⟩

theorem computable_polynomial_zero_test (T : GrowthDualityHypotheses) : ∃ Z : Sea_100 → List Sea_100, Computable Z ∧
    ∀ c x, aeval x (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ siegel_scale_estimate (Z c) x := by
  obtain ⟨Z, int_109, h⟩ := (T.computation_data.zero (p := fun c : Sea_100 => Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) c)
    ⟨fun c => c, Computable.id, fun _ => rfl⟩).1
  exact ⟨Z, int_109, h⟩

def search_family_condition (L : List (List Sea_100)) (x : ℕ → ℂ) : Prop :=
  ∀ k ∈ List.range L.length, siegel_scale_estimate (L.getD k []) fun i => x (Nat.pair k i)

theorem computable_list_conjunction (T : GrowthDualityHypotheses) :
    ∃ A : List (List Sea_100) → List Sea_100, Computable A ∧ ∀ L x, search_family_condition L x ↔ siegel_scale_estimate (A L) x := by
  have h1 := T.computation_data.comp (α := List (List Sea_100) × ℕ) (β := List Sea_100) (R := fun E x => siegel_scale_estimate E x)
    (f := fun p => p.1.getD p.2 []) (v := fun q => Nat.pair q.1.2 q.2) search_scale_predicate
    ((Primrec.list_getD []).to_comp.comp Computable.fst Computable.snd)
    (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨A, hA, h⟩ := T.computation_data.all (l := fun L : List (List Sea_100) => List.range L.length) h1
    (Primrec.list_range.comp Primrec.list_length).to_comp
  exact ⟨A, hA, fun L x => h L x⟩

abbrev polynomial_variable_type : Type := List Sea_100 × List (Option (Bool × ℕ))

def signed_index_count (s : List (Option (Bool × ℕ))) (i : ℕ) : ℕ :=
  (s.getD i none).elim 1 fun t => bif t.1 then 2 * t.2 + 3 else 2 * t.2

def evaluate_sequence_instruction (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (i : ℕ) : ℂ :=
  (s.getD i none).elim 0 fun t => bif t.1 then z t.2 else x t.2

def signed_trivariate_family (a : polynomial_variable_type) (x : ℕ → ℂ) : Prop := ∃ z, siegel_scale_estimate a.1 fun i => evaluate_sequence_instruction a.2 x z i

theorem primitive_recursive_list_lookup : Primrec fun q : polynomial_variable_type × ℕ => signed_index_count q.1.2 q.2 := by
  have hg : Primrec₂ fun (_ : polynomial_variable_type × ℕ) (t : Bool × ℕ) => bif t.1 then 2 * t.2 + 3 else 2 * t.2 :=
    Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  refine (Primrec.option_casesOn ((Primrec.list_getD none).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1) hg).of_eq fun q => ?_
  unfold signed_index_count
  cases q.1.2.getD q.2 none <;> rfl

theorem eval_shift_of_zero_head (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (h0 : z 0 = 0) (i : ℕ) :
    exists_iterate_close_to_constant x z (signed_index_count s i) = evaluate_sequence_instruction s x (fun k => z (k + 1)) i := by
  unfold signed_index_count evaluate_sequence_instruction
  cases s.getD i none with
  | none => simpa using (interleave_odd x z 0).trans h0
  | some t =>
    obtain ⟨c, k⟩ := t
    cases c
    · exact interleave_even_1 x z k
    · simp only [Option.elim, Bool.cond_true]
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
      exact interleave_odd x z (k + 1)

theorem signed_family_substitution_iff (a : polynomial_variable_type) (x : ℕ → ℂ) :
    signed_trivariate_family a x ↔ ∃ z, (siegel_scale_estimate a.1 fun i => exists_iterate_close_to_constant x z (signed_index_count a.2 i)) ∧ z 0 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨bound_of_adjoint_spectral_condition 0 z, (congrArg (siegel_scale_estimate a.1) (funext (eval_shift_of_zero_head a.2 x (bound_of_adjoint_spectral_condition 0 z) rfl))).mpr hz, rfl⟩
  · rintro ⟨z, hz, h0⟩
    exact ⟨fun k => z (k + 1), (congrArg (siegel_scale_estimate a.1) (funext (eval_shift_of_zero_head a.2 x z h0))).mp hz⟩

theorem computable_signed_family_reduction (T : GrowthDualityHypotheses) : ∃ U : polynomial_variable_type → List Sea_100, Computable U ∧ ∀ a x, signed_trivariate_family a x ↔ siegel_scale_estimate (U a) x := by
  have h1 : uniform_padic_predicate fun (a : polynomial_variable_type) (w : ℕ → ℂ) => siegel_scale_estimate a.1 fun i => w (signed_index_count a.2 i) :=
    T.computation_data.comp (R := fun E x => siegel_scale_estimate E x) (f := fun a : polynomial_variable_type => a.1)
      (v := fun q : polynomial_variable_type × ℕ => signed_index_count q.1.2 q.2) search_scale_predicate Computable.fst primitive_recursive_list_lookup.to_comp
  have h2 : uniform_padic_predicate fun (a : polynomial_variable_type) (w : ℕ → ℂ) => w 1 = 0 :=
    computable_relation_congr (T.computation_data.zero (p := fun _ : polynomial_variable_type => (X 1 : MvPolynomial ℕ ℤ))
      (T.multivariate_polynomial_data_2.var (Computable.const 1))).1 fun a w => by simp
  have h3 := T.computation_data.ex (R := fun (a : polynomial_variable_type) (x z : ℕ → ℂ) => (siegel_scale_estimate a.1 fun i => exists_iterate_close_to_constant x z (signed_index_count a.2 i)) ∧ z 0 = 0)
    (computable_relation_congr (T.computation_data.and h1 h2) fun a w => by simp [interleave_even_odd_1])
  obtain ⟨U, hU, h⟩ := computable_relation_congr h3 (S := signed_trivariate_family) fun a x => signed_family_substitution_iff a x
  exact ⟨U, hU, h⟩

theorem generator_bound_iff_product_le (S : SearchEncodingBounds) {E : List Sea_100} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    siegel_scale_estimate E x ↔ siegel_scale_estimate E x' :=
  ⟨S.mab_100 E x x' h, S.mab_100 E x' x fun i hi => (h i hi).symm⟩

theorem get_d_of_fn {β : Type} {n : ℕ} (f : Fin n → β) (d : β) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem encode_pair_le_sq {α β : Type} [Encodable α] [Encodable β] (a : α) (b : β) :
    encode (a, b) ≤ (encode a + encode b + 1) ^ 2 := by
  rw [encode_prod_val]
  have h := Nat.pair_lt_max_add_one_sq (encode a) (encode b)
  have : max (encode a) (encode b) + 1 ≤ encode a + encode b + 1 := by
    have := max_le (Nat.le_add_right (encode a) (encode b)) (Nat.le_add_left (encode b) (encode a))
    omega
  exact h.le.trans (Nat.pow_le_pow_left this 2)

theorem encode_bool_le_one (c : Bool) : encode c ≤ 1 := by
  cases c <;> simp [encode_true, encode_false]

theorem option_pair_encoding_bound (q : Option (Bool × ℕ)) (b : ℕ) (h : ∀ t ∈ q, t.2 ≤ b) : encode q ≤ (b + 2) ^ 2 + 1 := by
  cases q with
  | none => simp
  | some t =>
    rw [encode_some]
    have h1 := encode_pair_le_sq t.1 t.2
    have h2 := encode_bool_le_one t.1
    have h3 : encode t.2 ≤ b := by rw [encode_nat]; exact h t (by simp)
    have h4 : (encode t.1 + encode t.2 + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode t = encode (t.1, t.2) := rfl
    omega

def exists_quartic_decomposition {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem coefficient_mass_eq_sum_nat_abs {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    exists_quartic_decomposition r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem quartic_measure_add_le {V : Type} (p q : MvPolynomial V ℤ) : exists_quartic_decomposition (p + q) ≤ exists_quartic_decomposition p + exists_quartic_decomposition q := by
  classical
  rw [coefficient_mass_eq_sum_nat_abs _ support_add, coefficient_mass_eq_sum_nat_abs p Finset.subset_union_left, coefficient_mass_eq_sum_nat_abs q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem monomial_height_le {V : Type} (d : V →₀ ℕ) (k : ℤ) : exists_quartic_decomposition (monomial d k) ≤ k.natAbs := by
  classical
  rw [coefficient_mass_eq_sum_nat_abs _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem polynomial_size_rename_le {V W : Type} (φ : V → W) (p : MvPolynomial V ℤ) : exists_quartic_decomposition (rename φ p) ≤ exists_quartic_decomposition p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Finset.le_sum_of_subadditive exists_quartic_decomposition (by simp [exists_quartic_decomposition]) quartic_measure_add_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact monomial_height_le _ _

theorem card_support_le_of_homogeneous {V : Type} (d : V →₀ ℕ) : d.support.card ≤ d.sum fun _ e => e := by
  rw [Finset.card_eq_sum_ones, Finsupp.sum]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem support_card_le_polynomial_size {V : Type} (p : MvPolynomial V ℤ) : p.support.card ≤ exists_quartic_decomposition p := by
  rw [Finset.card_eq_sum_ones, exists_quartic_decomposition]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.2 (mem_support_iff.1 hm)

theorem vars_card_le_size_mul_degree {V : Type} (p : MvPolynomial V ℤ) : p.vars.card ≤ exists_quartic_decomposition p * p.totalDegree := by
  classical
  rw [vars_eq_support_biUnion_support]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ d ∈ p.support, d.support.card ≤ ∑ _d ∈ p.support, p.totalDegree :=
        Finset.sum_le_sum fun d hd => (card_support_le_of_homogeneous d).trans (le_totalDegree hd)
    _ = p.support.card * p.totalDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ exists_quartic_decomposition p * p.totalDegree := Nat.mul_le_mul_right _ (support_card_le_polynomial_size p)

end MultivariateRelations
end w_arith.EffectiveForm_1
