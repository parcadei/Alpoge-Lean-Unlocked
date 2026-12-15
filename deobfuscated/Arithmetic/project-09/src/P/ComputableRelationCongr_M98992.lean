import P.ExistsGeometricBoundOfGenerators_M55803

noncomputable section

namespace w_arith.SearchHeights_1.ramification_condition_3

open V.SchemeSetting_1

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem computable_relation_congr {R S : α → (ℕ → ℂ) → Prop} (h : uniform_padic_predicate R) (e : ∀ a x, R a x ↔ S a x) :
    uniform_padic_predicate S := by
  obtain ⟨E, hE, hR⟩ := h
  exact ⟨E, hE, fun a x => (e a x).symm.trans (hR a x)⟩

theorem sequence_relation_congr {R S : α → (ℕ → ℂ) → Prop} (h : sequence_relation_property R) (e : ∀ a x, R a x ↔ S a x) :
    sequence_relation_property S :=
  ⟨computable_relation_congr h.1 e, computable_relation_congr h.2 fun a x => not_congr (e a x)⟩

theorem eval_congr_of_eq_on_vars {φ ψ : α → (ℕ → ℂ) → ℂ} (h : RingExpr φ) (e : ∀ a x, φ a x = ψ a x) : RingExpr ψ := by
  have : φ = ψ := funext fun a => funext fun x => e a x
  exact this ▸ h

theorem computable_pred_of_primrec {P : α → Prop} (h : PrimrecPred P) : ComputablePred P := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, h.to_comp⟩

theorem sequence_relation_of_primrec (dl : ComputablePredicateRules) {P : α → Prop} (h : PrimrecPred P) :
    sequence_relation_property fun a (_ : ℕ → ℂ) => P a :=
  ⟨dl.pure (computable_pred_of_primrec h), dl.pure (computable_pred_of_primrec h.not)⟩

theorem ring_expr_comp_primrec (tendsto_coeff_sum_smul : ComputableRingExprRules) {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} (h : RingExpr φ) (hf : Primrec f) :
    RingExpr fun a x => φ (f a) x :=
  tendsto_coeff_sum_smul.comp h hf.to_comp Computable.snd

theorem ring_expr_nat_cast (tendsto_coeff_sum_smul : ComputableRingExprRules) {n : α → ℕ} (hn : Primrec n) : RingExpr fun a (_ : ℕ → ℂ) => (n a : ℂ) := by
  have := tendsto_coeff_sum_smul.sum (φ := fun (_ : α × ℕ) (_ : ℕ → ℂ) => ((1 : ℤ) : ℂ)) (tendsto_coeff_sum_smul.int (Computable.const 1))
    (Primrec.list_range.comp hn).to_comp
  exact eval_congr_of_eq_on_vars this fun a x => by simp

theorem ring_expr_computable_substitution (tendsto_coeff_sum_smul : ComputableRingExprRules) {T : α → List ℕ} (hT : Primrec T) :
    RingExpr fun (p : α × ℕ) x => exists_independent_subfamily_span_eq (T p.1) x p.2 :=
  tendsto_coeff_sum_smul.pick hT.to_comp (tendsto_coeff_sum_smul.var Computable.snd)

theorem sequence_relation_search_approximation (cl : ComputablePredicateClosure) (tendsto_coeff_sum_smul : ComputableRingExprRules) {Q : α → Sea_100} (hQ : Primrec Q)
    {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : RingExpr φ) (hψ : RingExpr ψ) :
    sequence_relation_property fun a x => is_search_approximation (Q a) (φ a x) fun i => ψ (a, i) x := by
  have hc := tendsto_coeff_sum_smul.cons hφ hψ
  have h1 := tendsto_coeff_sum_smul.eq (tendsto_coeff_sum_smul.val hQ.to_comp hc) (tendsto_coeff_sum_smul.int (Computable.const 0))
  have h2 := tendsto_coeff_sum_smul.not (tendsto_coeff_sum_smul.eq (tendsto_coeff_sum_smul.val (cl.deriv.comp (Computable.const 0) hQ.to_comp) hc)
    (tendsto_coeff_sum_smul.int (Computable.const 0)))
  exact sequence_relation_congr (tendsto_coeff_sum_smul.and h1 h2) fun a x => by simp [is_search_approximation]

end w_arith.SearchHeights_1.ramification_condition_3
