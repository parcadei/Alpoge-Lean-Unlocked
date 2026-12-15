import P.ModelLiftingPrinciples_M72197

open Filter

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open w_arith.PolynomialLinearAlgebra_1.Order

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma weight_distance_self (hW : NormalizedGroupWeight W δ) (g : Γ) : exists_involution_transversal W g g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [exists_involution_transversal, inv_mul_cancel]
  omega

private lemma transversal_one_left (hW : NormalizedGroupWeight W δ) (g : Γ) : exists_involution_transversal W 1 g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [exists_involution_transversal, inv_one, one_mul]
  omega

private lemma pairing_one_right (hW : NormalizedGroupWeight W δ) (g : Γ) : exists_involution_transversal W g 1 = 0 := by
  have h1 := hW.inv 1
  have h2 := hW.inv g
  simp only [inv_one] at h1
  simp only [exists_involution_transversal, mul_one]
  omega

private lemma group_form_swap (hW : NormalizedGroupWeight W δ) (g h : Γ) : exists_involution_transversal W h g = -exists_involution_transversal W g h := by
  have h1 := hW.inv (g⁻¹ * h)
  simp only [mul_inv_rev, inv_inv] at h1
  simp only [exists_involution_transversal]
  omega

private lemma transversal_relation_transitive (hW : NormalizedGroupWeight W δ) {a b c : Γ} (hab : exists_involution_transversal W a b = 1)
    (hbc : exists_involution_transversal W b c = 1) : exists_involution_transversal W a c = 1 := by
  have ha : a ≠ 1 := by rintro rfl; rw [transversal_one_left hW] at hab; omega
  have hc : c ≠ 1 := by rintro rfl; rw [pairing_one_right hW] at hbc; omega
  have hab' : a ≠ b := by rintro rfl; rw [weight_distance_self hW] at hab; omega
  have hbc' : b ≠ c := by rintro rfl; rw [weight_distance_self hW] at hbc; omega
  have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
  have key : exists_involution_transversal W a c = exists_involution_transversal W a b + exists_involution_transversal W b c - exists_involution_transversal W (a⁻¹ * b) (a⁻¹ * c) := by
    simp only [exists_involution_transversal, e]
    ring
  by_cases hac : a = c
  · subst hac
    rw [weight_distance_self hW, inv_mul_cancel, pairing_one_right hW] at key
    omega
  · have hne1 : a⁻¹ * b ≠ 1 := fun h => hab' (inv_mul_eq_one.mp h)
    have hne2 : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
    have h_loc_8920 : a⁻¹ * b ≠ a⁻¹ * c := fun h => hbc' (mul_left_cancel h)
    rcases hW.unit a c ha hc hac with h | h
    · exact h
    · rcases hW.unit _ _ hne1 hne2 h_loc_8920 with h' | h' <;> omega

end Orientation

private lemma derivative_bound_mem_adjoin {d : ℕ} (S : Finset (Fin d)) : card_le_of_derivative_lower_bound S ∈ fg_adjoin_and_is_transcendence_basis S := by
  unfold card_le_of_derivative_lower_bound exists_eventual_affine_exponent fg_adjoin_and_is_transcendence_basis
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem finite_set_criterion_4 : auxiliary_bound_condition_8 := by
  intro h_loc_16330 h_loc_8561 hchain d V _ _ ε S v h hS hoff r r' hr h_loc_13220
  have hW := h_loc_16330 d
  obtain ⟨-, exists_normalized_moment_derivative, h_arg_5390, -, hmul⟩ := h_loc_8561 d V ε v
  have h_mem_621 := derivative_bound_mem_adjoin S
  obtain ⟨-, hch⟩ := hchain d V ε S v
  obtain ⟨hnc, -, h_loc_1503, exi_115, -⟩ := hch h hS hoff
  have hD : ∀ g, exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ r * g) = exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ r) * exists_real_invertible_intertwiner ε v g := by
    intro g
    rw [(hmul _).1 g |>.2, h_loc_13220]
  have h_loc_23728 : ∀ k : ℕ, paired_branch_step ε v (card_le_of_derivative_lower_bound S ^ (r * k)) = v := by
    intro k
    induction k with
    | zero => simpa using exists_normalized_moment_derivative
    | succ k ih => rw [Nat.mul_succ, pow_add, ((hmul _).1 _).1, ih, h_loc_13220]
  have hS' : card_le_of_derivative_lower_bound S ^ r * h ∈ fg_adjoin_and_is_transcendence_basis S := mul_mem (pow_mem h_mem_621 r) hS
  have h_loc_8203 : uniform_polynomial_criterion ε S v (card_le_of_derivative_lower_bound S ^ r * h) := by
    intro n heq
    have e : card_le_of_derivative_lower_bound S ^ n = card_le_of_derivative_lower_bound S ^ r * card_le_of_derivative_lower_bound S ^ (n - r) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      ring
    rw [e, hD, hD] at heq
    exact hoff (n - r) (mul_left_cancel heq)
  obtain ⟨-, -, -, -, trace_bound_of_entry_bounds⟩ := hch _ hS' h_loc_8203
  have hx0 : exists_real_invertible_intertwiner ε v h ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, h_arg_5390] at this
  have hx1 : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ r * h) ≠ 1 := by
    have := h_loc_8203 0
    rwa [zpow_zero, h_arg_5390] at this
  have h_ne_zero_926 : exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ r * h) ≠ exists_real_invertible_intertwiner ε v h := by
    intro heq
    rw [hD] at heq
    exact hnc ⟨r, hr, by simpa using heq⟩
  have step : ∀ k : ℕ, exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (r * k) * h))
      (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (r * (k + 1)) * h)) = exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v h) (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ r * h)) := by
    intro k
    have := trace_bound_of_entry_bounds h hS hoff ((r * k : ℕ) : ℤ) v (by rw [zpow_natCast]; exact h_loc_23728 k)
    rwa [zpow_natCast, ← mul_assoc, ← pow_add, ← Nat.mul_succ] at this
  have h_loc_15013 : exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ r * h)) (exists_real_invertible_intertwiner ε v h) = 1 := by
    rcases hW.unit _ _ hx1 hx0 h_ne_zero_926 with h1 | h1
    · exact h1
    · exfalso
      have hlt : exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v h) (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ r * h)) = 1 := by
        rw [group_form_swap hW] at h1; omega
      have szp_100 : ∀ k : ℕ, exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε v h) (exists_real_invertible_intertwiner ε v (card_le_of_derivative_lower_bound S ^ (r * (k + 1)) * h)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hlt
        | succ k ih => exact transversal_relation_transitive hW ih ((step (k + 1)).trans hlt)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (exi_115 h)
      have h2 := hN (r * (N + 1)) (by nlinarith)
      have h3 := szp_100 N
      rw [group_form_swap hW] at h2
      omega
  intro heq
  rcases Nat.eq_zero_or_pos r' with rfl | hr'
  · rw [pow_zero, mul_one] at heq
    rw [heq, weight_distance_self hW] at h_loc_15013
    omega
  · have h2 := (h_loc_1503 r' hr').2
    rw [← heq, group_form_swap hW] at h2
    omega

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
