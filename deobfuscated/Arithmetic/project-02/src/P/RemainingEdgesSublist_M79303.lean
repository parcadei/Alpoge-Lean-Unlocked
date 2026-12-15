import P.ModelLiftingPrinciples_M72197

open w_arith.PolynomialLinearAlgebra_1.Order

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

private theorem transpose_eq_self_of_not_mem {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) (h : v ∉ e) :
    flat_condition_transpose e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    simp only [flat_condition_transpose, Sym2.lift_mk]
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private theorem edge_swap_involutive {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) : flat_condition_transpose e (flat_condition_transpose e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [flat_condition_transpose, Sym2.lift_mk]

private theorem translation_length_step {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (v : V) (i : Fin d)
    (l : List (Fin d)) : (translation_bound_of_steps ε v (i :: l)).2.length =
      (if v ∈ ε i then 1 else 0) + (translation_bound_of_steps ε (flat_condition_transpose (ε i) v) l).2.length := by
  by_cases h : v ∈ ε i
  · simp [translation_bound_of_steps, h, Nat.add_comm]
  · simp [translation_bound_of_steps, h, transpose_eq_self_of_not_mem _ _ h]

private theorem remaining_edges_sublist {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) :
    ∀ (l : List (Fin d)) (v : V), (translation_bound_of_steps ε v l).2.Sublist l
  | [], v => by simp [translation_bound_of_steps]
  | i :: l, v => by
    by_cases h : v ∈ ε i
    · simp only [translation_bound_of_steps, h, ite_true]
      exact (remaining_edges_sublist ε l _).cons_cons i
    · simp only [translation_bound_of_steps, h, ite_false]
      exact (remaining_edges_sublist ε l v).cons i

private theorem translation_length_eq_sum_card {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (A : Finset V) :
    ∀ l : List (Fin d), (∀ i ∈ l, ∀ v ∈ A, flat_condition_transpose (ε i) v ∈ A) →
      ∑ v ∈ A, (translation_bound_of_steps ε v l).2.length = (l.map fun i => Finset.card {v ∈ A | v ∈ ε i}).sum
  | [], _ => by simp [translation_bound_of_steps]
  | i :: l, hA => by
    have hl : ∀ j ∈ l, ∀ v ∈ A, flat_condition_transpose (ε j) v ∈ A := fun j hj => hA j (List.mem_cons_of_mem i hj)
    have hi : ∀ v ∈ A, flat_condition_transpose (ε i) v ∈ A := hA i List.mem_cons_self
    have hsum : ∑ v ∈ A, (translation_bound_of_steps ε (flat_condition_transpose (ε i) v) l).2.length = ∑ v ∈ A, (translation_bound_of_steps ε v l).2.length :=
      Finset.sum_nbij' (fun v => flat_condition_transpose (ε i) v) (fun v => flat_condition_transpose (ε i) v) hi hi
        (fun v _ => edge_swap_involutive _ v) (fun v _ => edge_swap_involutive _ v) (fun _ _ => rfl)
    simp only [translation_length_step, Finset.sum_add_distrib, hsum, translation_length_eq_sum_card ε A l hl, List.map_cons,
      List.sum_cons, Finset.sum_boole, Nat.cast_id]

private theorem card_incident_eq_ite {V : Type} [DecidableEq V] (e : Sym2 V) (he : ¬e.IsDiag) (A : Finset V)
    (hA : ∀ v ∈ A, flat_condition_transpose e v ∈ A) :
    Finset.card {v ∈ A | v ∈ e} = if ∃ v ∈ A, v ∈ e then 2 else 0 := by
  induction e using Sym2.ind with
  | h p q =>
    rw [Sym2.mk_isDiag_iff] at he
    have hp : p ∈ A → q ∈ A := fun h => by simpa [flat_condition_transpose, Sym2.lift_mk] using hA p h
    have hq : q ∈ A → p ∈ A := fun h => by simpa [flat_condition_transpose, Sym2.lift_mk] using hA q h
    split_ifs with h
    · obtain ⟨v, wed_100, h_loc_20351⟩ := h
      have h_mem_2162 : p ∈ A := by
        rcases Sym2.mem_iff.1 h_loc_20351 with rfl | rfl
        · exact wed_100
        · exact hq wed_100
      have : ({v ∈ A | v ∈ s(p, q)} : Finset V) = {p, q} := by
        ext w
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨h_mem_2162, Or.inl rfl⟩
          · exact ⟨hp h_mem_2162, Or.inr rfl⟩
      rw [this, Finset.card_pair he]
    · simp only [not_exists, not_and] at h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v wed_100 => h v wed_100

private theorem extension_matrix_retraction {d : ℕ} (normalForm : BoundedIntegralPolynomialData) (l : List (Fin d)) (hl : CompatibleValuationFamily l) : exists_extension_matrix_data (exists_eventual_affine_exponent l) = l := by
  have hex : ∃ l', CompatibleValuationFamily l' ∧ exists_eventual_affine_exponent l' = exists_eventual_affine_exponent l := ⟨l, hl, rfl⟩
  have hspec := Classical.epsilon_spec hex
  exact (normalForm d (exists_eventual_affine_exponent l)).unique hspec ⟨hl, rfl⟩

private theorem sum_filter_fin_range {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (((List.finRange n).filter (· ∈ S)).map f).sum = ∑ i ∈ S, f i := by
  have key : ∀ l : List (Fin n),
      ((l.filter (· ∈ S)).map f).sum = (l.map fun i => if i ∈ S then f i else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : a ∈ S <;> simp [h, ih]
  rw [key, ← Fin.sum_univ_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]


private theorem extension_indices_eq_filter (normalForm : BoundedIntegralPolynomialData) {d : ℕ} (S : Finset (Fin d)) :
    exists_extension_matrix_data (card_le_of_derivative_lower_bound S) = (List.finRange d).filter (· ∈ S) :=
  extension_matrix_retraction normalForm _ ((((List.pairwise_lt_finRange _).filter _).imp ne_of_lt).isChain)

private theorem ordered_list_translation_identity {d : ℕ} :
    ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → mul_eq_map_inv_of_inv_eq l = l.length - 1
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [mul_eq_map_inv_of_inv_eq]
  | a :: b :: l, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl List.mem_cons_self
    have exists_square_parameter_configuration : con_101 (some a) (some b) = 1 :=
      Int.sign_eq_one_of_pos (by have : (a : ℕ) < b := hab; omega)
    rw [mul_eq_map_inv_of_inv_eq, exists_square_parameter_configuration, ordered_list_translation_identity (b :: l) hl.of_cons (List.cons_ne_nil _ _)]
    simp only [List.length_cons]
    push_cast
    ring

private theorem extension_matrix_intertwiner_eq (normalForm : BoundedIntegralPolynomialData) (branch : PolynomialIdentityWitness) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (h : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S) ≠ 1) :
    set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S)) = ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S))).length : ℤ) - 1 := by
  have h_loc_1503 : ((translation_bound_of_steps ε v ((List.finRange d).filter (· ∈ S))).2).Pairwise (· < ·) :=
    ((List.pairwise_lt_finRange _).filter _).sublist (remaining_edges_sublist ε _ v)
  have h_loc_11417 : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S) = exists_eventual_affine_exponent (translation_bound_of_steps ε v ((List.finRange d).filter (· ∈ S))).2 := by
    rw [exists_real_invertible_intertwiner, extension_indices_eq_filter normalForm]
  have eva_108 : (translation_bound_of_steps ε v ((List.finRange d).filter (· ∈ S))).2 ≠ [] := by
    intro h0
    exact h (by rw [h_loc_11417, h0]; rfl)
  rw [h_loc_11417, extension_matrix_retraction normalForm _ (h_loc_1503.imp ne_of_lt).isChain, (branch d).1 _ (h_loc_1503.imp ne_of_lt).isChain]
  exact ordered_list_translation_identity _ h_loc_1503 eva_108

private theorem derivative_bound_mem_adjoin {d : ℕ} (S : Finset (Fin d)) : card_le_of_derivative_lower_bound S ∈ fg_adjoin_and_is_transcendence_basis S := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem branch_pow_of_fixed (compatibility_condition_15 : finite_norm_bound_2) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (g : Order.DirectionalValuationData (d + 2)) (v : V) (j : ℕ)
    (h : exists_real_invertible_intertwiner ε (paired_branch_step ε v g) (g ^ j) = 1) : exists_real_invertible_intertwiner ε v (g ^ j) = 1 := by
  have hW := compatibility_condition_15 d V ε
  have hmul : ∀ u a b, paired_branch_step ε u (a * b) = paired_branch_step ε (paired_branch_step ε u a) b ∧
      exists_real_invertible_intertwiner ε u (a * b) = exists_real_invertible_intertwiner ε u a * exists_real_invertible_intertwiner ε (paired_branch_step ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  have hlo_120 : ∀ u, paired_branch_step ε (paired_branch_step ε u g) g⁻¹ = u := fun u => by
    rw [← (hmul u g g⁻¹).1, mul_inv_cancel, (hW u).2.1]
  have hfix : paired_branch_step ε (paired_branch_step ε v g) (g ^ j) = paired_branch_step ε v g := by
    rw [← ((hW _).2.2.2.2 (g ^ j)).2.1, h, (hW _).2.1]
  have product_index_transfer : paired_branch_step ε (paired_branch_step ε v (g ^ j)) g = paired_branch_step ε v g := by
    rw [← (hmul v (g ^ j) g).1, ← pow_succ, pow_succ', (hmul v g (g ^ j)).1, hfix]
  have wed_100 : paired_branch_step ε v (g ^ j) = v := by
    rw [← hlo_120 (paired_branch_step ε v (g ^ j)), product_index_transfer, hlo_120]
  have h1 : exists_real_invertible_intertwiner ε v (g ^ (j + 1)) = exists_real_invertible_intertwiner ε v g := by
    rw [pow_succ', (hmul v g (g ^ j)).2, h, mul_one]
  have h2 : exists_real_invertible_intertwiner ε v (g ^ (j + 1)) = exists_real_invertible_intertwiner ε v (g ^ j) * exists_real_invertible_intertwiner ε v g := by
    rw [pow_succ, (hmul v (g ^ j) g).2, wed_100]
  exact mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)

private theorem edge_walk_interval_bound (normalForm : BoundedIntegralPolynomialData) (branch : PolynomialIdentityWitness) (compatibility_condition_15 : finite_norm_bound_2) (least : field_extension_parameter_condition)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (n : ℕ) : ∀ v : V, (∀ j ∈ Set.Icc 1 (n + 1), exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ j) ≠ 1) →
      set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
        ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ j)) (card_le_of_derivative_lower_bound S))).length : ℤ) - 2 * n - 1 := by
  have hW := compatibility_condition_15 d V ε
  have hmul : ∀ u a b, paired_branch_step ε u (a * b) = paired_branch_step ε (paired_branch_step ε u a) b ∧
      exists_real_invertible_intertwiner ε u (a * b) = exists_real_invertible_intertwiner ε u a * exists_real_invertible_intertwiner ε (paired_branch_step ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  induction n with
  | zero =>
    intro v eva_108
    have h1 := eva_108 1 ⟨le_rfl, le_rfl⟩
    rw [pow_one] at h1
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, (hW v).2.1, CharP.cast_eq_zero,
      mul_zero, sub_zero]
    exact extension_matrix_intertwiner_eq normalForm branch ε S v h1
  | succ n ih =>
    intro v eva_108
    set c := card_le_of_derivative_lower_bound S with hc
    set w := paired_branch_step ε v c with hw
    have hne' : ∀ j ∈ Set.Icc 1 (n + 1), exists_real_invertible_intertwiner ε w (c ^ j) ≠ 1 := fun j hj h0 =>
      eva_108 j ⟨hj.1, by have := hj.2; omega⟩ (branch_pow_of_fixed compatibility_condition_15 ε c v j h0)
    have hP : exists_real_invertible_intertwiner ε v (c ^ (n + 1 + 1)) = exists_real_invertible_intertwiner ε v c * exists_real_invertible_intertwiner ε w (c ^ (n + 1)) := by
      rw [pow_succ' c (n + 1), (hmul v c _).2]
    have hneq : exists_real_invertible_intertwiner ε v (c ^ (n + 1 + 1)) ≠ exists_real_invertible_intertwiner ε v c := by
      intro h
      rw [hP] at h
      exact eva_108 (n + 1) ⟨by omega, by omega⟩
        (branch_pow_of_fixed compatibility_condition_15 ε c v (n + 1) (mul_left_cancel (h.trans (mul_one _).symm)))
    have hl := least d V ε S v (c ^ (n + 1 + 1)) (Subgroup.pow_mem _ (derivative_bound_mem_adjoin S) _)
      (eva_108 (n + 1 + 1) ⟨by omega, le_rfl⟩) hneq
    rw [exists_involution_transversal, hP, inv_mul_cancel_left] at hl
    have h1 := eva_108 1 ⟨le_rfl, by omega⟩
    rw [pow_one] at h1
    have hbase := extension_matrix_intertwiner_eq normalForm branch ε S v h1
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε (paired_branch_step ε v (c ^ j)) c)).length : ℤ) =
        ∑ j ∈ Finset.range (n + 1), ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε (paired_branch_step ε w (c ^ j)) c)).length : ℤ) +
          ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε v c)).length : ℤ) := by
      rw [Finset.sum_range_succ', pow_zero, (hW v).2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', (hmul v c _).1]
    rw [hP, hsum]
    have := ih w hne'
    push_cast
    linarith

private theorem sum_extension_lengths (normalForm : BoundedIntegralPolynomialData) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (hε : ∀ i, ¬(ε i).IsDiag) (A : Finset V)
    (hA : ∀ i ∈ S, ∀ v ∈ A, flat_condition_transpose (ε i) v ∈ A) :
    ∑ v ∈ A, (exists_extension_matrix_data (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i} := by
  set L := (List.finRange (d + 2)).filter (· ∈ S) with hL
  have h_lt_522 : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have h_loc_7663 : exists_extension_matrix_data (card_le_of_derivative_lower_bound S) = L := extension_matrix_retraction normalForm L (h_lt_522.imp ne_of_lt).isChain
  have exists_bounded_lattice_generators_1 : ∀ v, exists_extension_matrix_data (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S)) = (translation_bound_of_steps ε v L).2 := fun v => by
    rw [exists_real_invertible_intertwiner, h_loc_7663]
    exact extension_matrix_retraction normalForm _ (((h_lt_522.sublist (remaining_edges_sublist ε L v)).imp ne_of_lt).isChain)
  have h_loc_18930 : ∀ i ∈ L, ∀ v ∈ A, flat_condition_transpose (ε i) v ∈ A := fun i hi => hA i (by simpa [hL] using hi)
  simp only [exists_bounded_lattice_generators_1]
  rw [translation_length_eq_sum_card ε A L h_loc_18930, hL, sum_filter_fin_range,
    Finset.sum_congr rfl fun i _ => card_incident_eq_ite (ε i) (hε i) A (hA i ‹_›)]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem finite_set_bound_13 : uniform_bound_condition_4 := by
  intro normalForm branch compatibility_condition_15 least d V _ _ ε S
  exact ⟨fun v n eva_108 => edge_walk_interval_bound normalForm branch compatibility_condition_15 least ε S n v eva_108,
    fun hε A hA => sum_extension_lengths normalForm ε S hε A hA⟩

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
