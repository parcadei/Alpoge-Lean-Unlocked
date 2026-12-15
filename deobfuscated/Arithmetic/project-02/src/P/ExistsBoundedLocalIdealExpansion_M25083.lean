import P.OrderedRootData_M33554

noncomputable section

namespace w_arith.EffectiveForm_1.archimedean_place_condition_1

open V.SchemeSetting_1 SearchHeights_1 Encodable

variable {α : Type} [Primcodable α]

theorem uniform_padic_predicate_congr {R S : α → (ℕ → ℂ) → Prop} (h : uniform_padic_predicate R) (e : ∀ a x, S a x ↔ R a x) :
    uniform_padic_predicate S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem sequence_relation_congr_1 {R S : α → (ℕ → ℂ) → Prop} (h : sequence_relation_property R) (e : ∀ a x, S a x ↔ R a x) :
    sequence_relation_property S :=
  ⟨uniform_padic_predicate_congr h.1 e, uniform_padic_predicate_congr h.2 fun a x => not_congr (e a x)⟩

theorem exists_bounded_local_ideal_expansion (T : GrowthDualityHypotheses) {φ : α → (ℕ → ℂ) → ℂ} (h : RingExpr φ) : sequence_relation_property fun a x => φ a x = 0 :=
  sequence_relation_congr_1 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem ring_expr_of_computable (T : GrowthDualityHypotheses) {c : α → Sea_100} (hc : Computable c) : RingExpr fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem ring_expr_shift (T : GrowthDualityHypotheses) {c : α → Sea_100} (hc : Computable c) :
    RingExpr fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

theorem cons_head_tail_1 (z : ℕ → ℂ) : bound_of_adjoint_spectral_condition (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem uniform_padic_predicate_exists_transform (T : GrowthDualityHypotheses) {B : α → (ℕ → ℂ) → Prop} (h : uniform_padic_predicate B) :
    uniform_padic_predicate fun a x => ∃ t, B a (bound_of_adjoint_spectral_condition t x) := by
  have wed_100 : Computable fun q : α × ℕ => if q.2 = 0 then 1 else 2 * (q.2 - 1) :=
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).to_comp
  have h1 := T.computation_data.comp h Computable.id wed_100
  have h2 : uniform_padic_predicate fun a (z : ℕ → ℂ) => B a (bound_of_adjoint_spectral_condition (z (2 * 0 + 1)) fun i => z (2 * i)) := by
    refine uniform_padic_predicate_congr h1 fun a z => ?_
    have e : (bound_of_adjoint_spectral_condition (z (2 * 0 + 1)) fun i => z (2 * i)) = fun i => z (if i = 0 then 1 else 2 * (i - 1)) := by
      funext i
      cases i with
      | zero => show z (2 * 0 + 1) = _; simp
      | succ n => show z (2 * n) = _; simp
    rw [e]
    exact Iff.rfl
  exact uniform_padic_predicate_congr (T.computation_data.ex (R := fun a x y => B a (bound_of_adjoint_spectral_condition (y 0) x)) h2) fun a x =>
    ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩

@[reducible] def complex_sequence_satisfies_search (b : List Sea_100 × Sea_100) (x : ℕ → ℂ) : Prop :=
  (∃ t, b.2.val (bound_of_adjoint_spectral_condition t x) ≠ 0) ∧ ((∀ t, siegel_scale_estimate b.1 (bound_of_adjoint_spectral_condition t x) → b.2.val (bound_of_adjoint_spectral_condition t x) = 0) ∨
    ∀ t, ¬siegel_scale_estimate b.1 (bound_of_adjoint_spectral_condition t x) → b.2.val (bound_of_adjoint_spectral_condition t x) = 0)

theorem search_procedure_list_predicate (T : GrowthDualityHypotheses) (hC : vanishing_relation_or_matrix_point_bound) :
    uniform_padic_predicate fun (b : List Sea_100 × Sea_100) x => complex_sequence_satisfies_search b x := by
  have h_loc_20222 : uniform_padic_predicate fun (b : List Sea_100 × Sea_100) (u : ℕ → ℂ) => siegel_scale_estimate b.1 u :=
    ⟨fun b => b.1, Computable.fst, fun _ _ => Iff.rfl⟩
  have eva_108 : uniform_padic_predicate fun (b : List Sea_100 × Sea_100) (u : ℕ → ℂ) => ¬b.2.val u = 0 :=
    (exists_bounded_local_ideal_expansion T (ring_expr_of_computable T Computable.snd)).2
  have d1 := uniform_padic_predicate_exists_transform T eva_108
  have d2 := hC _ _ (uniform_padic_predicate_exists_transform T (T.computation_data.and h_loc_20222 eva_108))
  have d3 := hC _ _ (uniform_padic_predicate_exists_transform T (T.computation_data.and (hC _ _ h_loc_20222) eva_108))
  refine uniform_padic_predicate_congr (T.computation_data.and d1 (T.computation_data.or d2 d3)) fun b x => ?_
  simp only [complex_sequence_satisfies_search, ne_eq, not_exists, not_and, not_not]

end w_arith.EffectiveForm_1.archimedean_place_condition_1
