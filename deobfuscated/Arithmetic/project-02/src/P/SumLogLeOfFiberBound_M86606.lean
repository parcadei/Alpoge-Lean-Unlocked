import P.ValuationEqExpNegOrder_M93538

noncomputable section
namespace w_arith.EffectiveForm_1.IdealGenerators_1
open IntermediateFieldIndependence_2
open scoped Classical

theorem card_filter_get_eq_count {α : Type} (l : List α) (P : α) :
    ((Finset.univ : Finset (Fin l.length)).filter (fun i => P = l.get i)).card = l.count P := by
  have h1 : (Finset.univ.val.map l.get : Multiset α) = (l : Multiset α) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  rw [← Multiset.coe_count, ← h1, Multiset.count_map]
  rfl

theorem card_filter_get_cast_eq_count {α : Type} (l : List α) (e : ℕ) (hl : l.length = e) (P : α) :
    ((Finset.univ : Finset (Fin e)).filter
      (fun i => P = l.get (Fin.cast hl.symm i))).card = l.count P := by
  subst hl
  exact card_filter_get_eq_count l P

theorem sum_log_le_of_fiber_bound {α : Type} {e : ℕ} (Q : Fin e → α) (s : Finset α) :
    ∑ P ∈ s, (Finset.univ.filter fun i => Q i = P).card ≤ e := by
  have h := Finset.card_eq_sum_card_fiberwise (f := Q)
    (s := Finset.univ.filter fun i => Q i ∈ s) (t := s)
    (by intro x hx; exact (Finset.mem_filter.mp hx).2)
  calc ∑ P ∈ s, (Finset.univ.filter fun i => Q i = P).card
      = ∑ P ∈ s, ((Finset.univ.filter fun i => Q i ∈ s).filter fun i => Q i = P).card :=
        Finset.sum_congr rfl fun P hP => by
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact ⟨h ▸ hP, h⟩
          · exact fun h => h.2
    _ = (Finset.univ.filter fun i => Q i ∈ s).card := h.symm
    _ ≤ e := (Finset.card_filter_le _ _).trans (by simp)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : Bou_101)
include L

theorem exists_indices_with_order_bound (f : K) (e : ℕ) : frobenius_filtration_independence_bound k f ≤ e ↔ ∃ Q : Fin e → Place_1 k K, ∀ P,
    ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧ P.finrank_le_sum_local_contributions (-A.card) f := by
  constructor
  · intro h
    haveI : Infinite (Place_1 k K) := L.algebraic_field_condition_1 k K
    obtain ⟨P0⟩ : Nonempty (Place_1 k K) := inferInstance
    by_cases hf : f = 0
    · exact ⟨fun _ => P0, fun P => ⟨∅, by simp, Or.inl hf⟩⟩
    let s := (IntermediateFieldIndependence_2.hol_100 k f).support
    have hs : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s := fun P h => mem_support_of_order_ne_zero L hf h
    let M : Multiset (Place_1 k K) := ∑ P ∈ s, Multiset.replicate (-P.valuation_pow_degree_le_of_total_degree_le f).toNat P
    have hcard : Multiset.card M ≤ e := by
      have h1 : (Multiset.card M : ℤ) = frobenius_filtration_independence_bound k f := by
        rw [pole_bound_eq_sum L hf s hs]
        simp only [M, Multiset.card_sum, Multiset.card_replicate]
        push_cast
        exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
      omega
    have h_loc_18314 : ∀ P, (-P.valuation_pow_degree_le_of_total_degree_le f).toNat ≤ Multiset.count P M := by
      intro P
      by_cases hP : P ∈ s
      · have hle : Multiset.replicate (-P.valuation_pow_degree_le_of_total_degree_le f).toNat P ≤ M :=
          Finset.single_le_sum (f := fun P : Place_1 k K => Multiset.replicate (-P.valuation_pow_degree_le_of_total_degree_le f).toNat P)
            (fun _ _ => Multiset.zero_le _) hP
        have := Multiset.count_le_of_le P hle
        rwa [Multiset.count_replicate_self] at this
      · have : P.valuation_pow_degree_le_of_total_degree_le f = 0 := by
          by_contra h0; exact hP (hs P h0)
        rw [this]; simp
    let l := M.toList ++ List.replicate (e - Multiset.card M) P0
    have hl : l.length = e := by
      simp only [l, List.length_append, Multiset.length_toList, List.length_replicate]; omega
    refine ⟨fun i => l.get (Fin.cast hl.symm i), fun P =>
      ⟨Finset.univ.filter (fun i => P = l.get (Fin.cast hl.symm i)),
        fun i hi => (Finset.mem_filter.mp hi).2.symm, ?_⟩⟩
    right
    rw [card_filter_get_cast_eq_count l e hl P]
    have h2 : Multiset.count P M ≤ l.count P := by
      have : Multiset.count P M ≤ Multiset.count P (l : Multiset (Place_1 k K)) := by
        apply Multiset.count_le_of_le
        simp only [l, ← Multiset.coe_add, Multiset.coe_toList]
        exact Multiset.le_add_right _ _
      rwa [Multiset.coe_count] at this
    have := h_loc_18314 P
    omega
  · rintro ⟨Q, hQ⟩
    by_cases hf : f = 0
    · rw [hf, frobenius_filtration_bound_zero]; exact Nat.zero_le _
    let s := (IntermediateFieldIndependence_2.hol_100 k f).support
    have hs : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s := fun P h => mem_support_of_order_ne_zero L hf h
    choose A hA1 hA2 using hQ
    have h1 : (frobenius_filtration_independence_bound k f : ℤ) ≤ ∑ P ∈ s, ((Finset.univ.filter fun i => Q i = P).card : ℤ) := by
      rw [pole_bound_eq_sum L hf s hs]
      refine Finset.sum_le_sum fun P _ => ?_
      have hc : (A P).card ≤ (Finset.univ.filter fun i => Q i = P).card :=
        Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1 P i hi⟩
      rcases hA2 P with h | h
      · exact absurd h hf
      simp only [max_def]; split_ifs <;> omega
    have h3 : (∑ P ∈ s, ((Finset.univ.filter fun i => Q i = P).card : ℤ)) ≤ e := by
      exact_mod_cast sum_log_le_of_fiber_bound Q s
    zify; linarith

end w_arith.EffectiveForm_1.IdealGenerators_1
