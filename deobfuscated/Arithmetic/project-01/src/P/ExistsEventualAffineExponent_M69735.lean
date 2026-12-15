module

public import P.LocalValuationTransfer_M87689

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2.NaturalScalarFamilyCondition
variable {k : ℕ} {Q : Type} (L : Fin 3 → (MarkedLabel → Q) → ℚ)

def exists_eventual_affine_exponent (w : Fin k → Fin 3) (z : MarkedLabel → Fin k → Q) : ℚ := ∏ i, L (w i) fun l => z l i

theorem prime_combination_eq_sum (τ : Fin 3 → ℕ) :
    prime_bound_finset_combination L k τ = ∑ w : Fin k → Fin 3, if ∀ c, #{i | w i = c} = τ c then exists_eventual_affine_exponent L w else 0 := by
  funext z
  rw [Finset.sum_apply]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

theorem marked_weight_eq_sum_words [DecidableEq Q] (h : L 0 + L 1 + L 2 = marked_label_weight_1 Q) :
    marked_label_weight_1 (Fin k → Q) = ∑ w : Fin k → Fin 3, exists_eventual_affine_exponent L w := by
  funext z
  have hsum : ∀ y, ∑ c, L c y = marked_label_weight_1 Q y := fun y => by rw [Fin.sum_univ_three, ← h]; rfl
  simp only [Finset.sum_apply, exists_eventual_affine_exponent]
  rw [← Fintype.prod_sum fun (i : Fin k) c => L c fun l => z l i]
  simp only [hsum, marked_label_weight_1, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun H i d => congrFun (H d) i, fun H d => funext fun i => H i d⟩

theorem sum_abs_word_weight_eq_product [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(exists_eventual_affine_exponent L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum fun i z => |(L (w i) z : ℝ)|]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [exists_eventual_affine_exponent, Rat.cast_prod, abs_prod]
  rfl

def word_subset_condition (w : Fin k → Fin 3) (M : Finset (Fin k)) : Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i

theorem exists_word_subset_of_card (w : Fin k → Fin 3) {μ : ℕ} (hμ : μ ≤ #{i | w i = 0}) : ∃ M, #M = μ ∧ word_subset_condition w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [word_subset_condition]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, hlt⟩ := ih (by omega)
    have eva_108 : (({i | w i = 0} : Finset (Fin k)) \ M).Nonempty := sdiff_nonempty_of_card_lt_card (by omega)
    obtain ⟨a, ha, stable_subspace_of_commuting_span⟩ := exists_min_image _ id eva_108
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, id, and_imp] at ha stable_subspace_of_commuting_span
    refine ⟨insert a M, by rw [card_insert_of_notMem ha.2, hM], forall_mem_insert .. |>.2 ⟨ha.1, h0⟩, ?_⟩
    intro i hi hw
    rw [mem_insert, not_or] at hi
    exact forall_mem_insert .. |>.2 ⟨lt_of_le_of_ne (stable_subspace_of_commuting_span i hw hi.2) (Ne.symm hi.1), hlt i hi.2 hw⟩

theorem word_subset_condition.plane_interpolation_bound {w : Fin k → Fin 3} {M M' : Finset (Fin k)} (h : word_subset_condition w M) (h' : word_subset_condition w M')
    (hc : #M = #M') : M = M' := by
  by_contra eva_108
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs : M ⊆ M' => eva_108 (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs : M' ⊆ M => eva_108 (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)

theorem product_comap_sum_formula (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    prime_bound_finset_combination L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * com_108 L k τ M z := by
  simp only [com_108, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · obtain ⟨M, hM, hf⟩ := exists_word_subset_of_card w (hμ.trans_eq (hw 0).symm)
    rw [sum_eq_single_of_mem M (mem_powersetCard_univ.2 hM), ite_eq_left ⟨hw, hf⟩, ← prod_mul_prod_compl M]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hf.1 i hi])
    · intro M' hM' eva_108
      rw [ite_eq_right fun H => eva_108 (word_subset_condition.plane_interpolation_bound H.2 hf ((mem_powersetCard_univ.1 hM').trans hM.symm)),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [ite_eq_right fun H => hw H.1, mul_zero]).symm

theorem comap_congr (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : MarkedLabel → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : com_108 L k τ M z = com_108 L k τ M z' := by
  refine sum_congr rfl fun w _ => if_congr Iff.rfl (prod_congr rfl fun i hi => ?_) rfl
  rw [funext fun l => h l i (mem_compl.1 hi)]

end finite_index_family_2.NaturalScalarFamilyCondition

end Ari_102
