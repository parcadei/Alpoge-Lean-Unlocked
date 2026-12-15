import P.ModelLiftingPrinciples_M72197

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteOrderedBasis
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma remaining_edges_sublist (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (translation_bound_of_steps ε v l).2.Sublist l
  | _, [] => by simp [translation_bound_of_steps]
  | v, i :: l => by
    unfold translation_bound_of_steps
    split_ifs
    · exact (remaining_edges_sublist ε _ l).cons_cons i
    · exact (remaining_edges_sublist ε v l).cons i

private lemma extension_compatible_and_restrict_eq (hN : BoundedIntegralPolynomialData) (g : Order.DirectionalValuationData d) : CompatibleValuationFamily (exists_extension_matrix_data g) ∧ exists_eventual_affine_exponent (exists_extension_matrix_data g) = g :=
  Classical.epsilon_spec (p := fun l => CompatibleValuationFamily l ∧ exists_eventual_affine_exponent l = g) (hN d g).exists

private lemma extension_matrix_data_unique (hN : BoundedIntegralPolynomialData) {g : Order.DirectionalValuationData d} {l : List (Fin d)} (hl : CompatibleValuationFamily l) (hw : exists_eventual_affine_exponent l = g) :
    exists_extension_matrix_data g = l :=
  (hN d g).unique (extension_compatible_and_restrict_eq hN g) ⟨hl, hw⟩

private lemma index_sign_eq_one_of_lt {a b : Fin d} (h : a < b) : con_101 (some a) (some b) = 1 := by
  simp only [con_101]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma increasing_list_rank_succ_eq_length : ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → mul_eq_map_inv_of_inv_eq l + 1 = l.length
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [mul_eq_map_inv_of_inv_eq]
  | a :: b :: t, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl (by simp)
    have ih := increasing_list_rank_succ_eq_length (b :: t) (List.Pairwise.of_cons hl) (by simp)
    simp only [mul_eq_map_inv_of_inv_eq, List.length_cons] at ih ⊢
    rw [index_sign_eq_one_of_lt hab]
    push_cast at ih ⊢
    omega

private lemma pairwise_lt_of_derivative_bound (hN : BoundedIntegralPolynomialData) (hW : finite_norm_bound_2) {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V) :
    (exists_extension_matrix_data (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S))).Pairwise (· < ·) := by
  have hL : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hK := hL.sublist (remaining_edges_sublist ε w ((List.finRange (d + 2)).filter (· ∈ S)))
  have h_loc_11417 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) = exists_eventual_affine_exponent (translation_bound_of_steps ε w ((List.finRange (d + 2)).filter (· ∈ S))).2 :=
    ((hW d V ε w).1 _).2
  rw [h_loc_11417, extension_matrix_data_unique hN (hK.imp fun h => ne_of_lt h).isChain rfl]
  exact hK

theorem integral_polynomial_graph_bound (hN : BoundedIntegralPolynomialData) (hB : PolynomialIdentityWitness) (hW : finite_norm_bound_2) (hBC : finite_norm_condition_3)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (v : V) (N : ℕ) (lie_103 : 0 < N) (h1 : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ N) = 1)
    (stable_subspace_of_commuting_span : ∀ j, 0 < j → j < N → exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ j) ≠ 1) :
    ∑ j ∈ Finset.range N, ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ j)) (card_le_of_derivative_lower_bound S))).length : ℤ) = 2 * N - 2 := by
  have hmul : ∀ w g h, exists_real_invertible_intertwiner ε w (g * h) = exists_real_invertible_intertwiner ε w g * exists_real_invertible_intertwiner ε (paired_branch_step ε w g) h :=
    fun w g h => (((hW d V ε w).2.2.2.2 g).1 h).2
  have h_loc_18928 : exists_extension_matrix_data (1 : Order.DirectionalValuationData (d + 2)) = [] := extension_matrix_data_unique hN (by simp [CompatibleValuationFamily]) (by simp [exists_eventual_affine_exponent])
  have hlen : ∀ w, exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) ≠ 1 →
      set_pow_induction_1 (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S)) = ((exists_extension_matrix_data (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S))).length : ℤ) - 1 := by
    intro w hw
    have eva_108 : exists_extension_matrix_data (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S)) ≠ [] := by
      intro h
      apply hw
      rw [← (extension_compatible_and_restrict_eq hN (exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S))).2, h]
      simp [exists_eventual_affine_exponent]
    have := increasing_list_rank_succ_eq_length _ (pairwise_lt_of_derivative_bound hN hW ε S w) eva_108
    show mul_eq_map_inv_of_inv_eq (exists_extension_matrix_data _) = _
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases n with _ | n
  · rw [zero_add, pow_one] at h1
    simp [(hW d V ε v).2.1, h1, h_loc_18928]
  · have hbc := (hBC d V ε S).1 v n (by
      intro j hj
      simp only [Set.mem_Icc] at hj
      exact stable_subspace_of_commuting_span j (by omega) (by omega))
    have hsplit : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (n + 1 + 1)) =
        exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (n + 1)) * exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ (n + 1))) (card_le_of_derivative_lower_bound S) := by
      rw [pow_succ]; exact hmul v _ _
    rw [hsplit] at h1
    have hinv := eq_inv_of_mul_eq_one_left h1
    have eva_108 : exists_real_invertible_intertwiner ε (paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ (n + 1))) (card_le_of_derivative_lower_bound S) ≠ 1 := by
      intro h
      exact stable_subspace_of_commuting_span (n + 1) (by omega) (by omega) (by rw [hinv, h, inv_one])
    rw [hinv, (hB (d + 2)).2.2.1, hlen _ eva_108] at hbc
    rw [Finset.sum_range_succ]
    push_cast
    linarith

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.card_eq_iff_closed.FiniteOrderedBasis
