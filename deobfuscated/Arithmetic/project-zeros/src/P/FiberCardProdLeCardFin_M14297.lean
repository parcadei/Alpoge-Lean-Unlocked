module

public import P.TendstoOfFlatValuationTransfer_M35571
public import P.MarkedResiduePairRelation_M04763

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2

variable {Y : Type} [Fintype Y] [DecidableEq Y]
theorem forall_marked_labels {p : MarkedLabel → Prop} :
    (∀ l, p l) ↔ p (marked_labels 0) ∧ p (marked_labels 1) ∧ p (marked_labels 2) ∧ p (marked_labels 3) := by
  simp [Prod.forall, Fin.forall_fin_two, Bool.forall_bool, marked_labels] <;> tauto

private theorem fiber_card_prod_le_card_fin {k : ℕ} (r : Fin k → Fin 4) (m : Fin 4 → ℕ)
    (hm : ∀ e, (univ.filter fun e' => r e' = e).card = m e) (e : Fin 4) :
    ∏ e' with r e' = e, Fintype.card Y ≤ Fintype.card (Fin (Fintype.card Y ^ m e)) := by
  simp [hm]

theorem permutation_statistic_product :
    permutation_statistic_condition marked_label (finite_product_integrality (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  refine tensor_comparison.trans ?_ (tensor_comparison_of_card_le_1 (en := marked_label) (A := fun _ => Y)
    (Fin.castSucc : Fin 3 → Fin 4) (fiber_card_prod_le_card_fin _ ![1, 1, 1, 0] (by decide)))
  refine tensor_comparison.sub' (fun _ a _ => a) fun x => ?_
  unfold finite_product_integrality eval_section_eq_edge_sum
  congr 1
  refine propext ⟨fun h _ => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
  have hx : ∀ l, x l = x (marked_labels 0) :=
    forall_marked_labels.2 ⟨rfl, (h 0).symm, (h 1).trans (h 2).symm, (h 2).symm⟩
  exact fun u _ v _ => (hx u).trans (hx v).symm

theorem permutation_statistic_card_pow [Nonempty Y] {T : (MarkedLabel → Y) → ℚ} (hT : Integral T) :
    permutation_statistic_condition marked_label T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  refine tensor_comparison.trans (tensor_comparison.tensor_of_local_factorization (en := fun e => marked_label (![0, 1, 2, 2] e)) (A := fun _ => Y)
    marked_labels (fun f x y => ![t fun l => cond l.2 (![y 2, y 3] l.1) (![x, y 0] l.1),
      if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] f)
    (fun f x y y' h => ?_) fun x => ?_)
    (tensor_comparison_of_card_le_1 (en := marked_label) (A := fun _ => Y) ![0, 1, 2, 2]
      (fiber_card_prod_le_card_fin _ ![1, 1, 2, 0] (by decide)))
  · fin_cases f
    · simp [h 0 false rfl, h 2 false rfl, h 3 false rfl]
    · simp [h 0 true rfl]
    · simp [h 1 false rfl]
    · simp [h 1 true rfl, h 2 true rfl, h 3 true rfl]
  rw [ht, Fintype.sum_eq_single ![x (marked_labels 1), x (marked_labels 2), x (marked_labels 2), x (marked_labels 3)]]
  · simp only [Fin.prod_univ_four]
    simp
    congr 1
    funext ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  · intro y hy
    rw [prod_eq_zero_iff]
    by_contra! h
    have h1 := h 1 (mem_univ _)
    have h2 := h 2 (mem_univ _)
    have h3 := h 3 (mem_univ _)
    simp at h1 h2 h3
    exact hy (funext fun i => by fin_cases i <;> simp [h1, h2, h3])

end finite_index_family_2

end Ari_102
