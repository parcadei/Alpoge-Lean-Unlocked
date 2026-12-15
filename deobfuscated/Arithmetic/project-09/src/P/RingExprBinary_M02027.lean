import P.EncardBoundedPolynomialPairsLe_M88488

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 Encodable mv_polynomial_specialization_1

namespace computable_polynomial_predicate_2

variable {α β : Type} [Primcodable α] [Primcodable β] (D : ComputablePredicateRules)
include D

theorem ring_expr_binary {φ ψ : α → (ℕ → ℂ) → ℂ} {op : ℂ → ℂ → ℂ} {Q : (ℕ → ℂ) → Prop}
    (hQ : uniform_padic_predicate fun (_ : α) z => Q z) (h_arg_9577 : ∀ z : ℕ → ℂ, Q z ↔ z 0 = op (z 3) (z 1))
    (hφ : RingExpr φ) (hψ : RingExpr ψ) : RingExpr fun a x => op (φ a x) (ψ a x) := by
  refine uniform_predicate_of_list_graph D (ring_expr_cond D hφ hψ) (l := fun _ => [true, false]) (Computable.const _) hQ fun a x => ?_
  simp only [h_arg_9577, iterate_close_zero, iterate_three_eq, first_iterate_eq_joint_value]
  exact (exists_bool_encoding_iff (G := fun u v => x 0 = op u v)).symm

theorem ring_expr_unary_of_graph {φ : α → (ℕ → ℂ) → ℂ} {op : α → ℂ → ℂ} {Q : α → (ℕ → ℂ) → Prop} (hQ : uniform_padic_predicate Q)
    (h_arg_9577 : ∀ a z, Q a z ↔ z 0 = op a (z 1)) (hφ : RingExpr φ) : RingExpr fun a x => op a (φ a x) := by
  refine uniform_predicate_of_list_graph D (ring_expr_prod_unit D hφ) (l := fun _ => [()]) (Computable.const _) hQ fun a x => ?_
  simp only [h_arg_9577, iterate_close_zero, first_iterate_eq_joint_value]
  exact (exists_basic_open_in_neighborhood (G := fun u => x 0 = op a u)).symm

theorem ring_expr_add (intermediate_field_matrix_2 : bombieri_lang_height_bound_2) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (hψ : RingExpr ψ) :
    RingExpr fun a x => φ a x + ψ a x :=
  ring_expr_binary D (op := (· + ·)) (uniform_padic_polynomial_zero D intermediate_field_matrix_2 (X 0 - (X 3 + X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem ring_expr_sub (intermediate_field_matrix_2 : bombieri_lang_height_bound_2) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (hψ : RingExpr ψ) :
    RingExpr fun a x => φ a x - ψ a x :=
  ring_expr_binary D (op := (· - ·)) (uniform_padic_polynomial_zero D intermediate_field_matrix_2 (X 0 - (X 3 - X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem gram_form_product_difference (intermediate_field_matrix_2 : bombieri_lang_height_bound_2) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (hψ : RingExpr ψ) :
    RingExpr fun a x => φ a x * ψ a x :=
  ring_expr_binary D (op := (· * ·)) (uniform_padic_polynomial_zero D intermediate_field_matrix_2 (X 0 - X 3 * X 1)) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem ring_expr_div (intermediate_field_matrix_2 : bombieri_lang_height_bound_2) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (hψ : RingExpr ψ) :
    RingExpr fun a x => φ a x / ψ a x := by
  have hQ : uniform_padic_predicate fun (_ : α) (z : ℕ → ℂ) => (z 1 = 0 ∧ z 0 = 0) ∨ (¬ z 1 = 0 ∧ z 0 * z 1 = z 3) :=
    computable_relation_congr (D.or (D.and (uniform_padic_polynomial_zero D intermediate_field_matrix_2 (X 1)) (uniform_padic_polynomial_zero D intermediate_field_matrix_2 (X 0)))
      (D.and (uniform_padic_predicate_aeval_ne_zero D intermediate_field_matrix_2 (X 1)) (uniform_padic_polynomial_zero D intermediate_field_matrix_2 (X 0 * X 1 - X 3)))) fun _ z => by
        simp [sub_eq_zero]
  refine ring_expr_binary D (op := (· / ·)) hQ (fun z => ?_) hφ hψ
  by_cases h : z 1 = 0
  · simp [h]
  · simp [h, eq_div_iff h]

theorem ring_expr_variable (intermediate_field_matrix_condition_8 : ComputablePredicateClosure) {f : α → ℕ} (hf : Computable f) : RingExpr fun a x => x (f a) :=
  computable_relation_congr (D.zero (intermediate_field_matrix_condition_8.sub (intermediate_field_matrix_condition_8.var (f := fun _ : α => 0) (Computable.const 0))
    (intermediate_field_matrix_condition_8.var (f := fun a => f a + 1) (by fun_prop)))).1 fun a x => by simp [sub_eq_zero]

theorem ring_expr_int_cast (intermediate_field_matrix_condition_8 : ComputablePredicateClosure) {f : α → ℤ} (hf : Computable f) : RingExpr fun a (_ : ℕ → ℂ) => (f a : ℂ) :=
  computable_relation_congr (D.zero (intermediate_field_matrix_condition_8.sub (intermediate_field_matrix_condition_8.var (f := fun _ : α => 0) (Computable.const 0)) (intermediate_field_matrix_condition_8.int hf))).1
    fun a x => by simp [sub_eq_zero]

theorem ring_expr_pow (intermediate_field_matrix_condition_8 : ComputablePredicateClosure) {φ : α → (ℕ → ℂ) → ℂ} {n : α → ℕ} (hφ : RingExpr φ) (hn : Computable n) :
    RingExpr fun a x => φ a x ^ n a := by
  have hP : is_admissible_polynomial_family fun a => (X 0 - ∏ _i ∈ Finset.range (n a), X 1 : MvPolynomial ℕ ℤ) :=
    intermediate_field_matrix_condition_8.sub (intermediate_field_matrix_condition_8.var (f := fun _ : α => 0) (Computable.const 0))
      (intermediate_field_matrix_condition_8.prod (p := fun _ : α × ℕ => (X 1 : MvPolynomial ℕ ℤ)) hn
        (intermediate_field_matrix_condition_8.var (f := fun _ : α × ℕ => 1) (Computable.const 1)))
  exact ring_expr_unary_of_graph D (op := fun a u => u ^ n a) (D.zero hP).1 (fun a z => by simp [sub_eq_zero]) hφ

theorem ring_expr_eval (intermediate_field_matrix_condition_8 : ComputablePredicateClosure) {c : α → Sea_100} {φ : α × ℕ → (ℕ → ℂ) → ℂ} (hc : Computable c) (hφ : RingExpr φ) :
    RingExpr fun a x => (c a).val fun i => φ (a, i) x := by
  have h0 : is_admissible_polynomial_family fun a => (c a).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨c, hc, fun _ => rfl⟩
  have h1 : is_admissible_polynomial_family fun q : α × ℕ => (X (2 * q.2 + 1) : MvPolynomial ℕ ℤ) := intermediate_field_matrix_condition_8.var (by fun_prop)
  have hP := intermediate_field_matrix_condition_8.sub (intermediate_field_matrix_condition_8.var (f := fun _ : α => 0) (Computable.const 0)) (intermediate_field_matrix_condition_8.subst h0 h1)
  refine uniform_predicate_of_list_graph D hφ (l := fun a => List.range (bound (c a))) (ind_102.val_166.exists_preimage_of_polynomial_relation (computable_field_bound_of_components hc))
    (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, search_procedure_aeval, iterate_close_zero, interleave_odd, encode_nat_eq, List.mem_range, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i => φ (a, i) fun i => x (i + 1), fun i _ => rfl, h⟩
  · rintro ⟨y, hy, h⟩
    rw [h]
    exact val_congr_of_eq_on_support _ fun m hm i hi => hy i (index_lt_procedure_bound _ m hm i hi)

theorem ring_expr_list_sum {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : RingExpr φ) (hl : Computable l) :
    RingExpr fun a x => ((l a).map fun b => φ (a, b) x).sum := by
  refine uniform_predicate_of_list_graph D hφ hl (uniform_predicate_eval_eq_zero D (P := fun a => list_search ((l a).map encode)) (computable_encoded_list_sum hl))
    fun a x => ?_
  simp only [list_sum_relation_eval, List.map_map, Function.comp_def, iterate_close_zero, interleave_odd, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem ring_expr_list_prod {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : RingExpr φ) (hl : Computable l) :
    RingExpr fun a x => ((l a).map fun b => φ (a, b) x).prod := by
  refine uniform_predicate_of_list_graph D hφ hl (uniform_predicate_eval_eq_zero D (P := fun a => list_search_procedure ((l a).map encode)) (com_121 hl))
    fun a x => ?_
  simp only [list_product_relation_eval, List.map_map, Function.comp_def, iterate_close_zero, interleave_odd, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem laurent_pair_equivariance (intermediate_field_matrix_condition_8 : ComputablePredicateClosure) {n : α → ℕ} {φ : α × ℕ × ℕ → (ℕ → ℂ) → ℂ} (hn : Computable n) (hφ : RingExpr φ) :
    RingExpr fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det := by
  have hP : is_admissible_polynomial_family fun a => (X 0 - (Matrix.of fun i j : Fin (n a) =>
      (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det) :=
    intermediate_field_matrix_condition_8.sub (intermediate_field_matrix_condition_8.var (f := fun _ : α => 0) (Computable.const 0))
      (intermediate_field_matrix_condition_8.det hn (intermediate_field_matrix_condition_8.var (f := fun q : α × ℕ × ℕ => 2 * encode (q.2.1, q.2.2) + 1) (by fun_prop)))
  refine uniform_predicate_of_list_graph D hφ (l := fun a => encard_bounded_polynomial_pairs_le (n a)) (computable_polynomial_pair_bound hn) (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, eval_det, iterate_close_zero, interleave_odd, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := ℕ × ℕ) k).elim 0 fun q => φ (a, q) fun i => x (i + 1),
      fun q _ => by dsimp only; rw [encodek]; rfl, ?_⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply, encodek]
    rfl
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hy _ (lift_mem_iff_polynomial_bound i.2 j.2)

theorem ring_expr_sum_and_prod {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {φ : α × β → (ℕ → ℂ) → ℂ}
    (he : filtration_pair_bound e) (hφ : RingExpr φ) :
    (RingExpr fun a x => ∑ i, φ (a, e a i) x) ∧ RingExpr fun a x => ∏ i, φ (a, e a i) x := by
  obtain ⟨L, hL, h_loc_16413⟩ := he
  refine ⟨eval_congr_of_eq_on_vars (ring_expr_list_sum D hφ hL) fun a x => ?_, eval_congr_of_eq_on_vars (ring_expr_list_prod D hφ hL) fun a x => ?_⟩
  · rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, h_loc_16413, Multiset.map_map]
    rfl
  · rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, h_loc_16413, Multiset.map_map]
    rfl

theorem ring_expr_adjoint_bound {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (hψ : RingExpr ψ) :
    RingExpr fun (p : α × ℕ) x => bound_of_adjoint_spectral_condition (φ p.1 x) (fun i => ψ (p.1, i) x) p.2 := by
  refine eval_congr_of_eq_on_vars (ring_expr_ite D (b := fun p : α × ℕ => p.2 = 0) (ind_102.val_166.computable_pred_eq Computable.snd (Computable.const 0))
    (ring_expr_reindex_computable D (f := (Prod.fst : α × ℕ → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (ring_expr_reindex_computable D (f := fun p : α × ℕ => (p.1, p.2 - 1)) (v := Prod.snd) hψ (by fun_prop) Computable.snd))
    fun p x => ?_
  obtain ⟨a, _ | k⟩ := p <;> rfl

theorem ring_expr_independent_span (intermediate_field_matrix_condition_8 : ComputablePredicateClosure) {T : α → List ℕ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hT : Computable T) (hψ : RingExpr ψ) :
    RingExpr fun (p : α × ℕ) x => exists_independent_subfamily_span_eq (T p.1) (fun i => ψ (p.1, i) x) p.2 := by
  have hg : Computable fun p : α × ℕ => (p.1, (T p.1).getD p.2 0) :=
    Computable.fst.pair (ind_102.val_166.computable_list_get_default (hT.comp Computable.fst) Computable.snd (Computable.const 0))
  refine eval_congr_of_eq_on_vars (ring_expr_ite D (b := fun p : α × ℕ => p.2 < (T p.1).length)
    (ind_102.val_166.prod_lt_prod_iff Computable.snd (ind_102.val_166.tuple_height (hT.comp Computable.fst)))
    (ring_expr_reindex_computable D (f := fun p : α × ℕ => (p.1, (T p.1).getD p.2 0)) (v := Prod.snd) hψ hg Computable.snd)
    (ring_expr_int_cast D intermediate_field_matrix_condition_8 (f := fun _ : α × ℕ => (0 : ℤ)) (Computable.const 0))) fun p x => ?_
  simp only [SearchHeights_1.exists_independent_subfamily_span_eq, get_default_map_eq_ite]
  split_ifs <;> simp

end computable_polynomial_predicate_2

end w_arith.SearchHeights_1
