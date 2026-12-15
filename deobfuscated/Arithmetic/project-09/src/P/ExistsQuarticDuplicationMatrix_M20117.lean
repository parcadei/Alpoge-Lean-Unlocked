import P.FirstIterateEqJointValue_M11758

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 Encodable mv_polynomial_specialization_1

namespace computable_polynomial_predicate_2

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem iterate_close_zero (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y 0 = x 0 := interleave_even_1 x y 0

theorem iterate_three_eq (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y 3 = y 1 := interleave_odd x y 1

theorem encode_true_1 : encode true = 1 := rfl

theorem encode_false_1 : encode false = 0 := rfl

theorem encode_nat_eq (n : ℕ) : encode n = n := rfl

theorem eval_congr_of_eq_on_vars {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (h : ∀ a x, φ a x = ψ a x) : RingExpr ψ :=
  computable_relation_congr hφ fun a x => by rw [h]

theorem exists_bool_encoding_iff {A B : ℂ} {G : ℂ → ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [true, false], y (encode b) = bif b then A else B) ∧ G (y 1) (y 0)) ↔ G A B := by
  constructor
  · rintro ⟨y, hy, hg⟩
    have h1 : y 1 = A := hy true (by simp)
    have h0 : y 0 = B := hy false (by simp)
    rwa [h1, h0] at hg
  · intro h
    refine ⟨fun k => if k = 1 then A else B, fun b _ => ?_, by simpa using h⟩
    cases b <;> rfl

theorem exists_basic_open_in_neighborhood {A : ℂ} {G : ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [()], y (encode b) = A) ∧ G (y 0)) ↔ G A :=
  ⟨fun ⟨y, hy, hg⟩ => by rwa [show y 0 = A from hy () (List.mem_singleton_self _)] at hg,
    fun h => ⟨fun _ => A, fun _ _ => rfl, h⟩⟩

variable (D : ComputablePredicateRules)
include D

theorem ring_expr_reindex_computable {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} {v : α × ℕ → ℕ} (hφ : RingExpr φ) (hf : Computable f)
    (wed_100 : Computable v) : RingExpr fun a x => φ (f a) fun i => x (v (a, i)) := by
  have hv' : Computable fun q : α × ℕ => if q.2 = 0 then 0 else v (q.1, q.2 - 1) + 1 :=
    ind_102.val_166.computable_ite (ind_102.val_166.computable_pred_eq Computable.snd (Computable.const 0)) (Computable.const 0) (by fun_prop)
  exact computable_relation_congr (D.comp hφ hf hv') fun a x => by simp

theorem ring_expr_shift_1 {φ : β → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) : RingExpr fun b x => φ b fun i => x (i + 1) :=
  ring_expr_reindex_computable D (f := id) (v := fun q : β × ℕ => q.2 + 1) hφ Computable.id (by fun_prop)

theorem ring_expr_prod_unit {φ : α → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) : RingExpr fun (p : α × Unit) x => φ p.1 x :=
  ring_expr_reindex_computable D (f := Prod.fst) (v := Prod.snd) hφ Computable.fst Computable.snd

theorem ring_expr_ite {φ ψ : α → (ℕ → ℂ) → ℂ} {b : α → Prop} [DecidablePred b] (hb : ComputablePred b)
    (hφ : RingExpr φ) (hψ : RingExpr ψ) : RingExpr fun a x => if b a then φ a x else ψ a x := by
  refine computable_relation_congr (D.or (D.and (D.pure hb) hφ) (D.and (D.pure hb.not) hψ)) fun a x => ?_
  by_cases h : b a <;> simp [h]

theorem ring_expr_cond {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (hψ : RingExpr ψ) :
    RingExpr fun (p : α × Bool) x => bif p.2 then φ p.1 x else ψ p.1 x := by
  refine eval_congr_of_eq_on_vars (ring_expr_ite D (b := fun p : α × Bool => p.2 = true)
    (ind_102.val_166.computable_pred_eq Computable.snd (Computable.const true))
    (ring_expr_reindex_computable D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (ring_expr_reindex_computable D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hψ Computable.fst Computable.snd)) fun p x => ?_
  obtain ⟨a, _ | _⟩ := p <;> rfl

theorem exists_quartic_duplication_matrix {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop} (hφ : RingExpr φ)
    (hl : Computable l) (hQ : uniform_padic_predicate Q) :
    uniform_padic_predicate fun a x => ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (exists_iterate_close_to_constant x y) := by
  have wed_100 : Computable fun q : (α × β) × ℕ => if q.2 = 0 then 2 * encode q.1.2 + 1 else 2 * (q.2 - 1) :=
    ind_102.val_166.computable_ite (ind_102.val_166.computable_pred_eq Computable.snd (Computable.const 0)) (by fun_prop) (by fun_prop)
  have h1 : uniform_padic_predicate fun (p : α × β) z => z (2 * encode p.2 + 1) = φ p fun j => z (2 * j) :=
    computable_relation_congr (D.comp (f := id) hφ Computable.id wed_100) fun p z => by simp
  have h2 : uniform_padic_predicate fun a z => (∀ b ∈ l a, z (2 * encode b + 1) = φ (a, b) fun j => z (2 * j)) ∧ Q a z :=
    D.and (D.all h1 hl) hQ
  refine D.ex (R := fun a x y => (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (exists_iterate_close_to_constant x y))
    (computable_relation_congr h2 fun a z => ?_)
  rw [interleave_even_odd_1]

theorem uniform_predicate_of_list_graph {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop}
    {ψ : α → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (hl : Computable l) (hQ : uniform_padic_predicate Q)
    (h : ∀ a x, x 0 = ψ a (fun i => x (i + 1)) ↔
      ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) fun i => x (i + 1)) ∧ Q a (exists_iterate_close_to_constant x y)) : RingExpr ψ :=
  computable_relation_congr (exists_quartic_duplication_matrix D (ring_expr_shift_1 D hφ) hl hQ) fun a x => (h a x).symm

theorem uniform_predicate_eval_eq_zero {P : α → Sea_100} (hP : Computable P) : uniform_padic_predicate fun a z => (P a).val z = 0 :=
  computable_relation_congr (D.zero (p := fun a => (P a).val X) ⟨P, hP, fun _ => rfl⟩).1 fun a z => by rw [aeval_constant_tuple]

theorem uniform_padic_polynomial_zero (intermediate_field_matrix_2 : bombieri_lang_height_bound_2) (P : MvPolynomial ℕ ℤ) : uniform_padic_predicate fun (_ : α) z => aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (intermediate_field_matrix_2 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).1

theorem uniform_padic_predicate_aeval_ne_zero (intermediate_field_matrix_2 : bombieri_lang_height_bound_2) (P : MvPolynomial ℕ ℤ) :
    uniform_padic_predicate fun (_ : α) z => ¬ aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (intermediate_field_matrix_2 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).2

end computable_polynomial_predicate_2

end w_arith.SearchHeights_1
