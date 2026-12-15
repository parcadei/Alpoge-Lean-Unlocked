import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val.FiniteValuationFamily

open scoped NNReal Classical

variable {k : Type} [Field k] (β : Valuation k ℝ≥0) {s : ℕ} (b : Fin s → k)

theorem valuation_sub_le_max_2 (a c e : k) : β (a - e) ≤ max (β (a - c)) (β (c - e)) := by
  have h := β.map_add (a - c) (c - e)
  rwa [sub_add_sub_cancel] at h

theorem valuation_sub_eq_right_of_sub_lt {a c e : k} (h : β (a - c) < β (c - e)) : β (a - e) = β (c - e) := by
  have h' := β.map_add_eq_of_lt_right h
  rwa [sub_add_sub_cancel] at h'

theorem valuation_sub_eq_of_lt {a c e : k} (h : β (c - e) < β (a - c)) : β (a - e) = β (a - c) := by
  have h' := β.map_add_eq_of_lt_left h
  rwa [sub_add_sub_cancel] at h'

theorem valuation_sub_pos_of_injective (hb : Function.Injective b) {i j : Fin s} (h : j ≠ i) : 0 < β (b i - b j) := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
  exact fun e => h (hb e).symm

theorem exists_least_nearest_predecessor (i : Fin s) : ∃ q : Fin s, (q < i ∨ (q = i ∧ ∀ j, ¬ j < i)) ∧
    (∀ j < i, β (b i - b q) ≤ β (b i - b j)) ∧
    (∀ j < i, β (b i - b j) = β (b i - b q) → q ≤ j) := by
  classical
  by_cases h : ∃ j, j < i
  · set S := Finset.univ.filter (· < i) with hS
    have eva_108 : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simp [hS, hj]⟩
    obtain ⟨eventually_eq_of_equal_invariants, h_mem_2073, hj0⟩ := S.exists_min_image (fun j => β (b i - b j)) eva_108
    set T := S.filter (fun j => ∀ j' ∈ S, β (b i - b j) ≤ β (b i - b j')) with hT
    have h_ne_zero_192 : T.Nonempty := ⟨eventually_eq_of_equal_invariants, Finset.mem_filter.2 ⟨h_mem_2073, hj0⟩⟩
    have hmem := Finset.mem_filter.1 (T.min'_mem h_ne_zero_192)
    refine ⟨T.min' h_ne_zero_192, ?_, ?_, ?_⟩
    · left
      simpa [hS] using hmem.1
    · intro j hj
      exact hmem.2 j (by simp [hS, hj])
    · intro j hj heq
      apply T.min'_le
      refine Finset.mem_filter.2 ⟨by simp [hS, hj], fun j' hj' => ?_⟩
      rw [heq]
      exact hmem.2 j' hj'
  · exact ⟨i, Or.inr ⟨rfl, fun j hj => h ⟨j, hj⟩⟩, fun j hj => (h ⟨j, hj⟩).elim,
      fun j hj _ => (h ⟨j, hj⟩).elim⟩

structure LeastNearestPredecessor (p : Fin s → Fin s) : Prop where
  parent_lt_or_minimal : ∀ i, p i < i ∨ (p i = i ∧ ∀ j, ¬ j < i)
  mab_100 : ∀ i, ∀ j < i, β (b i - b (p i)) ≤ β (b i - b j)
  exists_scalar_transform_of_homogeneous : ∀ i, ∀ j < i, β (b i - b j) = β (b i - b (p i)) → p i ≤ j

variable {β b} {p : Fin s → Fin s}

theorem LeastNearestPredecessor.ad_span_le_iff (hp : LeastNearestPredecessor β b p) (i : Fin s) : p i ≤ i := by
  rcases hp.parent_lt_or_minimal i with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem LeastNearestPredecessor.predecessor_lt_of_ne (hp : LeastNearestPredecessor β b p) {i : Fin s} (h : p i ≠ i) : p i < i :=
  lt_of_le_of_ne (hp.ad_span_le_iff i) h

theorem LeastNearestPredecessor.exists_local_analytic_factorization (hp : LeastNearestPredecessor β b p) {i l : Fin s} (h : β (b l - b i) < β (b i - b (p i))) :
    i ≤ l := by
  by_contra h_linIndep_29
  have hli := not_le.1 h_linIndep_29
  have h1 := hp.mab_100 i l hli
  rw [β.map_sub_swap (b l) (b i)] at h
  exact absurd h1 (not_le.2 h)

theorem LeastNearestPredecessor.dir_103 (hp : LeastNearestPredecessor β b p) {i q : Fin s}
    (h : β (b i - b q) ≤ β (b i - b (p i))) : p i ≤ q := by
  rcases lt_or_ge q i with hq | hq
  · exact hp.exists_scalar_transform_of_homogeneous i q hq (le_antisymm h (hp.mab_100 i q hq))
  · exact (hp.ad_span_le_iff i).trans hq

theorem LeastNearestPredecessor.valuation_base_change_of_order_one (hp : LeastNearestPredecessor β b p) {i l : Fin s} (intermediate_valuation_condition_holds_2 : i ≠ l) (hl : p l < l) :
    β (b l - b i) < β (b i - b (p i)) ↔ β (b (p l) - b i) < β (b i - b (p i)) := by
  constructor
  · intro h
    have hi : i < l := lt_of_le_of_ne (hp.exists_local_analytic_factorization h) intermediate_valuation_condition_holds_2
    have h1 : β (b (p l) - b l) < β (b i - b (p i)) := by
      rw [β.map_sub_swap]
      exact (hp.mab_100 l i hi).trans_lt h
    exact (valuation_sub_le_max_2 β _ (b l) _).trans_lt (max_lt h1 h)
  · intro h
    by_contra hn'
    have hn := not_lt.1 hn'
    have hi : i < l := (hp.exists_local_analytic_factorization h).trans_lt hl
    have he : β (b l - b (p l)) = β (b l - b i) := by
      refine valuation_sub_eq_of_lt β ?_
      rw [β.map_sub_swap]
      exact h.trans_le hn
    have h_loc_5482 : i = p l := le_antisymm (hp.exists_local_analytic_factorization h) (hp.exists_scalar_transform_of_homogeneous l i hi he.symm)
    subst h_loc_5482
    have hpp : p (p l) ≠ p l := by
      intro e
      rw [e, sub_self, Valuation.map_zero] at h
      exact lt_irrefl _ h
    have hq : p (p l) < p l := hp.predecessor_lt_of_ne hpp
    have h_loc_8304 : p (p l) < l := hq.trans hl
    have hle : β (b l - b (p (p l))) ≤ β (b l - b (p l)) :=
      (valuation_sub_le_max_2 β _ (b (p l)) _).trans (max_le le_rfl hn)
    have h3 := hp.exists_scalar_transform_of_homogeneous l _ h_loc_8304 (le_antisymm hle (hp.mab_100 l _ h_loc_8304))
    exact absurd h3 (not_le.2 hq)

theorem LeastNearestPredecessor.sum_predecessor_differences (hp : LeastNearestPredecessor β b p) (hb : Function.Injective b) (u : Fin s → k)
    (z : Fin s) (hz : ∀ j, z ≤ j) (l : Fin s) :
    ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) = u l - u z := by
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  rcases hp.parent_lt_or_minimal l with hl | ⟨hl, stable_subspace_of_commuting_span⟩
  · have h_loc_4613 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) =
        insert l (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases intermediate_valuation_condition_holds_2 : i = l
      · subst intermediate_valuation_condition_holds_2
        refine iff_of_true ?_ (Or.inl rfl)
        rw [sub_self, Valuation.map_zero]
        exact valuation_sub_pos_of_injective β b hb hl.ne
      · rw [hp.valuation_base_change_of_order_one intermediate_valuation_condition_holds_2 hl]
        simp [intermediate_valuation_condition_holds_2]
    have hnot : l ∉ (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => absurd (hp.exists_local_analytic_factorization h) (not_le.2 hl)
    rw [h_loc_4613, Finset.sum_insert hnot, ih (p l) hl]
    ring
  · have hz' : z = l := le_antisymm (hz l) (not_lt.1 (stable_subspace_of_commuting_span z))
    have h0 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      rcases (hp.exists_local_analytic_factorization h).lt_or_eq with h' | h'
      · exact stable_subspace_of_commuting_span i h'
      · subst h'
        rw [hl, sub_self, Valuation.map_zero] at h
        exact lt_irrefl _ h
    rw [h0, Finset.sum_empty, hz', sub_self]

theorem LeastNearestPredecessor.trace_dual_embedding_orthogonality (hp : LeastNearestPredecessor β b p) (hb : Function.Injective b) (u r : Fin s → k)
    (hr : ∑ i, r i = 0) :
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp
  have hz : ∀ j : Fin s, (⟨0, hs⟩ : Fin s) ≤ j := fun j => Fin.mk_le_of_le_val (Nat.zero_le _)
  calc ∑ i, u i * r i = ∑ l, r l * (u l - u ⟨0, hs⟩) := by
        have h1 : (∑ l, r l * (u l - u ⟨0, hs⟩)) = ∑ l, u l * r l - u ⟨0, hs⟩ * ∑ l, r l := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [h1, hr, mul_zero, sub_zero]
    _ = ∑ l, r l * ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) := by
        exact Finset.sum_congr rfl fun l _ => by rw [hp.sum_predecessor_differences hb u _ hz l]
    _ = _ := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

theorem LeastNearestPredecessor.exists_predecessor_at_distance (hp : LeastNearestPredecessor β b p) (hb : Function.Injective b) {i l : Fin s} (hi : p i ≠ i)
    (hl : β (b l - b (p i)) = β (b i - b (p i))) :
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j := by
  have has_matrix_derivative_at_ratio : 0 < β (b i - b (p i)) := valuation_sub_pos_of_injective β b hb hi
  have h_mem_1551 : l ∈ Finset.univ.filter fun j => β (b l - b j) < β (b i - b (p i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_self, Valuation.map_zero]
    exact has_matrix_derivative_at_ratio
  obtain ⟨j, h_mem_1796, h_arg_3068⟩ : ∃ j ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))),
      ∀ j' ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))), j ≤ j' :=
    ⟨_, Finset.min'_mem _ ⟨l, h_mem_1551⟩, fun j' h => Finset.min'_le _ j' h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h_mem_1796 h_arg_3068
  have hjl : β (b j - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have hjm : β (b j - b (p i)) = β (b i - b (p i)) :=
    (valuation_sub_eq_right_of_sub_lt β (hjl.trans_eq hl.symm)).trans hl
  have local_valuation_transfer_of_variable_family : β (b i - b j) ≤ β (b i - b (p i)) :=
    (valuation_sub_le_max_2 β _ (b (p i)) _).trans (max_le le_rfl (by rw [β.map_sub_swap, hjm]))
  have h_loc_18113 : j ≠ p i := by
    intro e
    rw [e, hl] at h_mem_1796
    exact lt_irrefl _ h_mem_1796
  have h_le_2117 : p i < j := lt_of_le_of_ne (hp.dir_103 local_valuation_transfer_of_variable_family) (Ne.symm h_loc_18113)
  have h_le_8549 : ∀ j' < j, β (b i - b (p i)) ≤ β (b j - b j') := by
    intro j' hj'
    have h1 : β (b i - b (p i)) ≤ β (b l - b j') :=
      not_lt.1 fun h => absurd (h_arg_3068 j' h) (not_le.2 hj')
    rw [valuation_sub_eq_right_of_sub_lt β (hjl.trans_le h1)]
    exact h1
  have hpj : p j < j := by
    rcases hp.parent_lt_or_minimal j with h | ⟨_, h⟩
    · exact h
    · exact absurd h_le_2117 (h _)
  have hdj : β (b j - b (p j)) = β (b i - b (p i)) :=
    le_antisymm (hjm ▸ hp.mab_100 j _ h_le_2117) (h_le_8549 _ hpj)
  have h_loc_11367 : p j = p i := by
    refine le_antisymm (hp.exists_scalar_transform_of_homogeneous j _ h_le_2117 (hjm.trans hdj.symm)) (hp.dir_103 ?_)
    exact (valuation_sub_le_max_2 β _ (b j) _).trans (max_le local_valuation_transfer_of_variable_family hdj.le)
  refine ⟨j, h_loc_11367, hjm, h_mem_1796, fun j' h_le_6205 hj' => ?_⟩
  have h_lt_711 : β (b j' - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have h_loc_17590 : β (b j' - b (p i)) = β (b i - b (p i)) :=
    (valuation_sub_eq_right_of_sub_lt β (h_lt_711.trans_eq hl.symm)).trans hl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have h1 := hp.mab_100 j' j h
    rw [h_le_6205, h_loc_17590] at h1
    have h2 : β (b j' - b j) < β (b i - b (p i)) :=
      (valuation_sub_le_max_2 β _ (b l) _).trans_lt (max_lt h_lt_711 h_mem_1796)
    exact absurd h1 (not_le.2 h2)
  · exact h.symm
  · exact absurd (h_arg_3068 j' hj') (not_le.2 h)

end w_arith.ValuedFieldExtensions_5.Val.FiniteValuationFamily

namespace w_arith.ValuedFieldExtensions_5.Val

theorem valuation_bound_on_finite_sets : absolute_value_valuation_criterion_alias := by
  unfold absolute_value_valuation_criterion_alias exists_ultrametric_parent_decomposition
  intro k _ β s b hb
  choose p hA hB hC using FiniteValuationFamily.exists_least_nearest_predecessor β b
  have hp : FiniteValuationFamily.LeastNearestPredecessor β b p := ⟨hA, hB, hC⟩
  exact ⟨p, fun u r hr => hp.trace_dual_embedding_orthogonality hb u r hr, fun i hi l hl => hp.exists_predecessor_at_distance hb hi hl⟩

end w_arith.ValuedFieldExtensions_5.Val
