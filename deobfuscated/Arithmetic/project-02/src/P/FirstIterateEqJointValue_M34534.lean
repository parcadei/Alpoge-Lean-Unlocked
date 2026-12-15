import P.RationalAdjointSpan_M74189
noncomputable section
namespace w_arith.EffectiveForm_1.ComputablePolynomial
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable
open scoped Classical

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem uniform_padic_congr {R S : α → (ℕ → ℂ) → Prop} (h : uniform_padic_predicate R) (e : ∀ a x, S a x ↔ R a x) : uniform_padic_predicate S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem estimate_invariant {R S : α → (ℕ → ℂ) → Prop} (h : sequence_relation_property R) (e : ∀ a x, S a x ↔ R a x) :
    sequence_relation_property S :=
  ⟨uniform_padic_congr h.1 e, uniform_padic_congr h.2 fun a x => not_congr (e a x)⟩

theorem eval_congr_of_eq_on_vars {φ ψ : α → (ℕ → ℂ) → ℂ} (h : RingExpr φ) (e : ∀ a x, ψ a x = φ a x) : RingExpr ψ := by
  have : ψ = φ := funext fun a => funext fun x => e a x
  rw [this]
  exact h

theorem sequence_relation_of_uniform_padic (C : EffectiveForm_1.vanishing_relation_or_matrix_point_bound) {R : α → (ℕ → ℂ) → Prop} (h : uniform_padic_predicate R) : sequence_relation_property R :=
  ⟨h, C α R h⟩

theorem uniform_padic_predicate_reindex_2 (T : GrowthDualityHypotheses) {R : β → (ℕ → ℂ) → Prop} {S : α → (ℕ → ℂ) → Prop} (h : uniform_padic_predicate R) {f : α → β}
    {v : α × ℕ → ℕ} (hf : Computable f) (wed_100 : Computable v)
    (e : ∀ a x, S a x ↔ R (f a) fun i => x (v (a, i))) : uniform_padic_predicate S :=
  uniform_padic_congr (T.computation_data.comp h hf wed_100) e

@[simp] theorem interleave_even_1 (x y : ℕ → ℂ) (i : ℕ) : exists_iterate_close_to_constant x y (2 * i) = x i := by
  simp [exists_iterate_close_to_constant]

@[simp] theorem interleave_odd (x y : ℕ → ℂ) (i : ℕ) : exists_iterate_close_to_constant x y (2 * i + 1) = y i := by
  have : (2 * i + 1) / 2 = i := by omega
  simp [exists_iterate_close_to_constant, this, Nat.add_mod]

@[simp] theorem iterate_close_zero (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y 0 = x 0 := interleave_even_1 x y 0

@[simp] theorem first_iterate_eq_joint_value (x y : ℕ → ℂ) : exists_iterate_close_to_constant x y 1 = y 0 := interleave_odd x y 0

theorem interleave_even_odd_1 (w : ℕ → ℂ) : exists_iterate_close_to_constant (fun i => w (2 * i)) (fun i => w (2 * i + 1)) = w := by
  funext i
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> simp

theorem exists_complex_iff_exists_sequence {P : ℂ → Prop} : (∃ τ, P τ) ↔ ∃ y : ℕ → ℂ, P (y 0) :=
  ⟨fun ⟨τ, h⟩ => ⟨fun _ => τ, h⟩, fun ⟨y, h⟩ => ⟨y 0, h⟩⟩

theorem uniform_padic_exists_1 (T : GrowthDualityHypotheses) {R : α → (ℕ → ℂ) → Prop} (h : uniform_padic_predicate R) :
    uniform_padic_predicate fun a x => ∃ y, R a (exists_iterate_close_to_constant x y) :=
  T.computation_data.ex (R := fun a x y => R a (exists_iterate_close_to_constant x y)) (uniform_padic_congr h fun a z => by rw [interleave_even_odd_1])

theorem uniform_padic_siegel_estimate : uniform_padic_predicate fun (E : List Sea_100) x => siegel_scale_estimate E x := ⟨id, Computable.id, fun _ _ => Iff.rfl⟩

theorem theta_term_at_zero (T : GrowthDualityHypotheses) : RingExpr fun (_ : α) (_ : ℕ → ℂ) => (0 : ℂ) :=
  eval_congr_of_eq_on_vars (T.term.int (f := fun _ => (0 : ℤ)) (Computable.const 0)) fun _ _ => by simp

theorem ring_expr_one (T : GrowthDualityHypotheses) : RingExpr fun (_ : α) (_ : ℕ → ℂ) => (1 : ℂ) :=
  eval_congr_of_eq_on_vars (T.term.int (f := fun _ => (1 : ℤ)) (Computable.const 1)) fun _ _ => by simp

theorem ring_expr_nat_cast (T : GrowthDualityHypotheses) {n : α → ℕ} (hn : Computable n) : RingExpr fun a (_ : ℕ → ℂ) => (n a : ℂ) :=
  eval_congr_of_eq_on_vars (T.term.sum (β := ℕ) (φ := fun _ _ => (1 : ℂ)) (l := fun a => List.range (n a)) (ring_expr_one T)
    (Primrec.list_range.to_comp.comp hn)) fun a _ => by simp

theorem ring_expr_inv (T : GrowthDualityHypotheses) {φ : α → (ℕ → ℂ) → ℂ} (h : RingExpr φ) : RingExpr fun a x => (φ a x)⁻¹ :=
  eval_congr_of_eq_on_vars (T.term.div (ring_expr_one T) h) fun _ _ => by simp

theorem ring_expr_zero_relation (T : GrowthDualityHypotheses) {φ : α → (ℕ → ℂ) → ℂ} (h : RingExpr φ) : sequence_relation_property fun a x => φ a x = 0 :=
  T.term.eq h (theta_term_at_zero T)

theorem counting_factors_ne_zero (T : GrowthDualityHypotheses) {φ ψ : α → (ℕ → ℂ) → ℂ} (h : RingExpr φ) (h' : RingExpr ψ) :
    sequence_relation_property fun a x => φ a x ≠ ψ a x :=
  T.term.not (T.term.eq h h')

theorem adjoint_translation_comparison (T : GrowthDualityHypotheses) {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (h : sequence_relation_property R) (hn : Computable n) :
    sequence_relation_property fun a x => ∀ i ≤ n a, R (a, i) x :=
  estimate_invariant (T.term.below h (Computable.succ.comp hn)).1 fun a x => by
    simp only [Nat.lt_succ_iff]

@[simp] theorem prepend_zero_1 {R : Type} (a : R) (x : ℕ → R) : bound_of_adjoint_spectral_condition a x 0 = a := rfl

@[simp] theorem prepend_succ_index {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : bound_of_adjoint_spectral_condition a x (i + 1) = x i := rfl

theorem prepend_apply {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : bound_of_adjoint_spectral_condition a x k = if k = 0 then a else x (k - 1) := by
  cases k <;> simp [bound_of_adjoint_spectral_condition]

theorem primrec_pred_eq_zero : PrimrecPred fun k : ℕ => k = 0 := Primrec.eq.comp Primrec.id (Primrec.const 0)

theorem ring_expr_prepend_one (T : GrowthDualityHypotheses) : RingExpr fun (k : ℕ) x => bound_of_adjoint_spectral_condition 1 x k :=
  eval_congr_of_eq_on_vars (T.term.ite primrec_pred_eq_zero.computablePred (ring_expr_one T)
    (T.term.var (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp)) fun k x => prepend_apply 1 x k

theorem local_mean_square_limit (T : GrowthDualityHypotheses) : RingExpr fun (p : ℕ × ℕ) x => EffectiveForm_1.mat_100 p.1 x p.2 :=
  eval_congr_of_eq_on_vars (T.term.ite (b := fun p : ℕ × ℕ => p.2 < 2 * p.1)
    (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)).computablePred
    (T.term.var Computable.snd) (theta_term_at_zero T)) fun _ _ => rfl

theorem adjoint_spectral_estimate (T : GrowthDualityHypotheses) : RingExpr fun (p : ℕ × ℕ) x => bound_of_adjoint_spectral_condition 1 (EffectiveForm_1.mat_100 p.1 x) p.2 :=
  eval_congr_of_eq_on_vars (T.term.ite (b := fun p : ℕ × ℕ => p.2 = 0) (primrec_pred_eq_zero.comp Primrec.snd).computablePred
    (ring_expr_one T) (T.term.comp (local_mean_square_limit T) (f := fun p : ℕ × ℕ => (p.1, p.2 - 1))
      (v := fun q : (ℕ × ℕ) × ℕ => q.2)
      (Primrec.pair Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))).to_comp Computable.snd))
    fun p _ => prepend_apply 1 _ p.2

def algebraic_search_list (N : ℕ) : List Sea_100 := (List.range (N + 1)).filterMap (decode₂ Sea_100)

theorem mem_search_list_iff {N : ℕ} {q : Sea_100} : q ∈ algebraic_search_list N ↔ encode q ≤ N := by
  rw [algebraic_search_list, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [← Option.mem_def, mem_decode₂] at h
    rw [h]
    exact Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  · intro h
    exact ⟨encode q, List.mem_range.2 (Nat.lt_succ_of_le h), Option.mem_def.1 (mem_decode₂.2 rfl)⟩

theorem computable_algebraic_search_list_1 : Computable algebraic_search_list :=
  (Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ) (Primrec.decode₂.comp Primrec.snd).to₂).to_comp

theorem valuation_operator_bounds_relation (T : GrowthDualityHypotheses) {N : α → ℕ} (hN : Computable N) {y : α → (ℕ → ℂ) → ℂ}
    {z : α × ℕ → (ℕ → ℂ) → ℂ} (hy : RingExpr y) (hz : RingExpr z) :
    sequence_relation_property fun a x => EffectiveForm_1.ValuationOperatorBounds (N a) (y a x) fun u => z (a, u) x := by
  have hy' : RingExpr fun (b : (α × ℕ) × Sea_100) x => y b.1.1 x :=
    T.term.comp hy (f := fun b : (α × ℕ) × Sea_100 => b.1.1) (v := fun p : ((α × ℕ) × Sea_100) × ℕ => p.2)
      (Computable.fst.comp Computable.fst) Computable.snd
  have hl : RingExpr fun (b : (α × ℕ) × Sea_100) x => ((b.1.2 + 1 : ℕ) : ℂ) * y b.1.1 x :=
    T.term.mul (ring_expr_nat_cast T (n := fun b : (α × ℕ) × Sea_100 => b.1.2 + 1)
      (Computable.succ.comp (Computable.snd.comp Computable.fst))) hy'
  have hz' : RingExpr fun (q : ((α × ℕ) × Sea_100) × ℕ) x => z (q.1.1.1, q.2) x :=
    T.term.comp hz (f := fun q : ((α × ℕ) × Sea_100) × ℕ => (q.1.1.1, q.2))
      (v := fun p : (((α × ℕ) × Sea_100) × ℕ) × ℕ => p.2)
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd) Computable.snd
  have hc : RingExpr fun (q : ((α × ℕ) × Sea_100) × ℕ) x => bound_of_adjoint_spectral_condition (y q.1.1.1 x)⁻¹ (fun u => z (q.1.1.1, u) x) q.2 :=
    T.term.cons (φ := fun (b : (α × ℕ) × Sea_100) x => (y b.1.1 x)⁻¹)
      (ψ := fun (q : ((α × ℕ) × Sea_100) × ℕ) x => z (q.1.1.1, q.2) x) (ring_expr_inv T hy') hz'
  have hr : RingExpr fun (b : (α × ℕ) × Sea_100) x => b.2.val (bound_of_adjoint_spectral_condition (y b.1.1 x)⁻¹ fun u => z (b.1.1, u) x) :=
    T.term.val (c := fun b : (α × ℕ) × Sea_100 => b.2) Computable.snd hc
  have hq := (T.term.list_witness_eq (l := fun a' : α × ℕ => algebraic_search_list (N a'.1)) (T.term.eq hl hr)
    (computable_algebraic_search_list_1.comp (hN.comp Computable.fst))).2
  have hm := (T.term.below hq (n := fun a => N a + 1) (Computable.succ.comp hN)).2
  refine estimate_invariant hm fun a x => ?_
  simp only [EffectiveForm_1.ValuationOperatorBounds, Nat.lt_succ_iff, mem_search_list_iff]

end w_arith.EffectiveForm_1.ComputablePolynomial
