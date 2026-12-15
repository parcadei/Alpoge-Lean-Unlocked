import P.ModelLiftingPrinciples_M72197

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.FintypeFinset
open w_arith.PolynomialLinearAlgebra_1.Order

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk

variable (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma paired_branch_step_mul (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε v (g * h) = paired_branch_step ε (paired_branch_step ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

lemma intertwiner_cocycle (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε v (g * h) = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

lemma paired_branch_step_one_2 (v : V) : paired_branch_step ε v 1 = v := (hW d V ε v).2.1

lemma intertwiner_one_1 (v : V) : exists_real_invertible_intertwiner ε v 1 = 1 := (hW d V ε v).2.2.1

lemma branch_step_return (v : V) (g : Order.DirectionalValuationData (d + 2)) : paired_branch_step ε v (exists_real_invertible_intertwiner ε v g) = paired_branch_step ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

lemma paired_branch_pow_factorial_eq (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V) (g : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε v (g ^ m) = v := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul]
  induction k with
  | zero => simp [paired_branch_step_one_2 hW ε]
  | succ k ih => rw [pow_succ, paired_branch_step_mul hW ε, ih, ((hW d V ε v).2.2.2.2 g).2.2.2.2.1]

lemma inverse_power_fixes_vector (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V)
    (g : Order.DirectionalValuationData (d + 2)) : paired_branch_step ε v (g ^ m)⁻¹ = v := by
  have h := paired_branch_step_mul hW ε v (g ^ m)⁻¹ (g ^ m)
  rw [inv_mul_cancel, paired_branch_step_one_2 hW ε, paired_branch_pow_factorial_eq hW ε m hm] at h
  exact h.symm

lemma intertwiner_congr_mul (u : V) (z x y w : Order.DirectionalValuationData (d + 2)) (hz : paired_branch_step ε u z = u)
    (h : exists_real_invertible_intertwiner ε u x = exists_real_invertible_intertwiner ε u y) : exists_real_invertible_intertwiner ε u (z * x * w) = exists_real_invertible_intertwiner ε u (z * y * w) := by
  have he : paired_branch_step ε u x = paired_branch_step ε u y := by
    rw [← branch_step_return hW ε u x, h, branch_step_return hW ε u y]
  rw [mul_assoc, mul_assoc, intertwiner_cocycle hW ε u z (x * w), intertwiner_cocycle hW ε u z (y * w), hz,
    intertwiner_cocycle hW ε u x, intertwiner_cocycle hW ε u y, h, he]

end Walk

lemma derivative_bound_mem_adjoin (S : Finset (Fin (d + 2))) : card_le_of_derivative_lower_bound S ∈ fg_adjoin_and_is_transcendence_basis S := by
  unfold card_le_of_derivative_lower_bound exists_eventual_affine_exponent fg_adjoin_and_is_transcendence_basis
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

section h_arg_10810

variable (hC : normalized_group_weight_for_all_degrees)
include hC

lemma both_ne_one_of_pairing_eq_one (a b : Order.DirectionalValuationData (d + 2)) (h : exists_involution_transversal set_pow_induction_1 a b = 1) :
    a ≠ 1 ∧ b ≠ 1 := by
  have h1 : set_pow_induction_1 (1 : Order.DirectionalValuationData (d + 2)) = 0 := by
    have := (hC d).inv 1
    rw [inv_one] at this
    omega
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · subst ha
    simp [exists_involution_transversal, h1] at h
  · subst hb
    simp only [exists_involution_transversal, mul_one, h1, (hC d).inv] at h
    omega

end h_arg_10810

section h_arg_12965

variable (hC : normalized_group_weight_for_all_degrees)
include hC

lemma directional_valuation_one : set_pow_induction_1 (1 : Order.DirectionalValuationData (d + 2)) = 0 := by
  have h := (hC d).inv 1
  rw [inv_one] at h
  linarith

lemma transversal_antisymm (a b : Order.DirectionalValuationData (d + 2)) : exists_involution_transversal set_pow_induction_1 a b = -exists_involution_transversal set_pow_induction_1 b a := by
  have h := (hC d).inv (b⁻¹ * a)
  rw [mul_inv_rev, inv_inv] at h
  unfold exists_involution_transversal
  linarith

lemma group_pairing_self (a : Order.DirectionalValuationData (d + 2)) : exists_involution_transversal set_pow_induction_1 a a = 0 := by
  unfold exists_involution_transversal
  rw [inv_mul_cancel, directional_valuation_one hC]
  ring

lemma transversal_one_left (b : Order.DirectionalValuationData (d + 2)) : exists_involution_transversal set_pow_induction_1 1 b = 0 := by
  unfold exists_involution_transversal
  rw [inv_one, one_mul, directional_valuation_one hC]
  ring

lemma pairing_one_right (a : Order.DirectionalValuationData (d + 2)) : exists_involution_transversal set_pow_induction_1 a 1 = 0 := by
  rw [transversal_antisymm hC, transversal_one_left hC, neg_zero]

lemma transversal_bounds (a b : Order.DirectionalValuationData (d + 2)) :
    exists_involution_transversal set_pow_induction_1 a b ≤ 1 ∧ -1 ≤ exists_involution_transversal set_pow_induction_1 a b := by
  by_cases ha : a = 1
  · subst ha; rw [transversal_one_left hC]; omega
  by_cases hb : b = 1
  · subst hb; rw [pairing_one_right hC]; omega
  by_cases hab : a = b
  · subst hab; rw [group_pairing_self hC]; omega
  rcases (hC d).unit a b ha hb hab with h | h <;> omega

omit hC in
lemma transversal_triangle_bound (x y z : Order.DirectionalValuationData (d + 2)) :
    exists_involution_transversal set_pow_induction_1 x y + exists_involution_transversal set_pow_induction_1 y z = exists_involution_transversal set_pow_induction_1 x z + exists_involution_transversal set_pow_induction_1 (x⁻¹ * y) (x⁻¹ * z) := by
  unfold exists_involution_transversal
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]
  ring

lemma transversal_relation_transitive {x y z : Order.DirectionalValuationData (d + 2)} (h₁ : exists_involution_transversal set_pow_induction_1 x y = 1)
    (h₂ : exists_involution_transversal set_pow_induction_1 y z = 1) : exists_involution_transversal set_pow_induction_1 x z = 1 := by
  have h := transversal_triangle_bound x y z
  have b₁ := transversal_bounds hC x z
  have b₂ := transversal_bounds hC (x⁻¹ * y) (x⁻¹ * z)
  omega

end h_arg_12965

section Boundary

variable (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma paired_branch_inv_fixed (u : V) (x : Order.DirectionalValuationData (d + 2)) (h : paired_branch_step ε u x = u) :
    paired_branch_step ε u x⁻¹ = u := by
  have := paired_branch_step_mul hW ε u x x⁻¹
  rw [mul_inv_cancel, paired_branch_step_one_2 hW ε, h] at this
  exact this.symm

lemma criterion_pow_mul (S : Finset (Fin (d + 2))) (u : V) (j : ℤ) (y : Order.DirectionalValuationData (d + 2))
    (hz : paired_branch_step ε u (card_le_of_derivative_lower_bound S ^ j) = u) (hy : uniform_polynomial_criterion ε S u y) : uniform_polynomial_criterion ε S u (card_le_of_derivative_lower_bound S ^ j * y) := by
  intro n hn
  apply hy (n - j)
  have hz' := paired_branch_inv_fixed hW ε u _ hz
  have := intertwiner_congr_mul hW ε u (card_le_of_derivative_lower_bound S ^ j)⁻¹ _ _ 1 hz' hn
  rw [mul_one, mul_one, inv_mul_cancel_left, ← zpow_neg, ← zpow_add] at this
  rw [this, neg_add_eq_sub]

lemma criterion_mul_pow {m : ℕ} (hm : (Fintype.card V).factorial ∣ m) (S : Finset (Fin (d + 2)))
    (u : V) (y : Order.DirectionalValuationData (d + 2)) (hy : uniform_polynomial_criterion ε S u y) : uniform_polynomial_criterion ε S u (y * card_le_of_derivative_lower_bound S ^ m) := by
  intro n hn
  apply hy (n - m)
  have hE : paired_branch_step ε u (y * card_le_of_derivative_lower_bound S ^ m) = paired_branch_step ε u (card_le_of_derivative_lower_bound S ^ n) := by
    rw [← branch_step_return hW ε u, hn, branch_step_return hW ε u]
  have hsplit : card_le_of_derivative_lower_bound S ^ n = card_le_of_derivative_lower_bound S ^ (n - m) * card_le_of_derivative_lower_bound S ^ m := by
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel]
  rw [hsplit, intertwiner_cocycle hW ε, intertwiner_cocycle hW ε] at hn
  rw [hsplit, paired_branch_step_mul hW ε, paired_branch_step_mul hW ε, paired_branch_pow_factorial_eq hW ε m hm,
    paired_branch_pow_factorial_eq hW ε m hm] at hE
  rw [hE] at hn
  exact mul_right_cancel hn

end Boundary

lemma exists_intertwiner_of_basis (hC : normalized_group_weight_for_all_degrees) (hW : finite_norm_bound_2) (h_le_3895 : ProjectiveKobayashiChain)
    (ε : Fin (d + 2) → Sym2 V) (m : ℕ) (hm : (Fintype.card V).factorial ∣ m)
    (S : Finset (Fin (d + 2))) (u : V) (r : Order.DirectionalValuationData (d + 2)) (hr : r ∈ fg_adjoin_and_is_transcendence_basis S) :
    exists_real_invertible_intertwiner ε u ((card_le_of_derivative_lower_bound S ^ m)⁻¹ * r * card_le_of_derivative_lower_bound S ^ m) = exists_real_invertible_intertwiner ε u r ∨
      exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u r) (exists_real_invertible_intertwiner ε u ((card_le_of_derivative_lower_bound S ^ m)⁻¹ * r * card_le_of_derivative_lower_bound S ^ m)) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · left
    simp
  have hcu : paired_branch_step ε u (card_le_of_derivative_lower_bound S ^ m) = u := paired_branch_pow_factorial_eq hW ε m hm u _
  have h_loc_22841 : paired_branch_step ε u (card_le_of_derivative_lower_bound S ^ m)⁻¹ = u := inverse_power_fixes_vector hW ε m hm u _
  have h_mem_621 : card_le_of_derivative_lower_bound S ∈ fg_adjoin_and_is_transcendence_basis S := derivative_bound_mem_adjoin S
  have h_loc_8925 : ∀ k : ℕ, card_le_of_derivative_lower_bound S ^ k ∈ fg_adjoin_and_is_transcendence_basis S := fun k => pow_mem h_mem_621 k
  by_cases hoff : uniform_polynomial_criterion ε S u r
  swap
  · left
    simp only [uniform_polynomial_criterion, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    rw [intertwiner_congr_mul hW ε u _ _ _ _ h_loc_22841 hn]
    have : (card_le_of_derivative_lower_bound S ^ m)⁻¹ * card_le_of_derivative_lower_bound S ^ n * card_le_of_derivative_lower_bound S ^ m = card_le_of_derivative_lower_bound S ^ n := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      ring
    rw [this, hn]
  right
  have h_loc_15607 : paired_branch_step ε u (card_le_of_derivative_lower_bound S ^ (m : ℤ)) = u := by rw [zpow_natCast]; exact hcu
  have h_loc_8000 : ∀ y, uniform_polynomial_criterion ε S u y → uniform_polynomial_criterion ε S u (card_le_of_derivative_lower_bound S ^ m * y) := fun y hy => by
    have := criterion_pow_mul hW ε S u (m : ℤ) y h_loc_15607 hy
    rwa [zpow_natCast] at this
  have h_loc_177 : uniform_polynomial_criterion ε S u (r * card_le_of_derivative_lower_bound S ^ m) := criterion_mul_pow hW ε hm S u r hoff
  have h_loc_11490 : ∀ k : ℕ, uniform_polynomial_criterion ε S u (card_le_of_derivative_lower_bound S ^ (m * k) * r) ∧ card_le_of_derivative_lower_bound S ^ (m * k) * r ∈ fg_adjoin_and_is_transcendence_basis S := by
    intro k
    induction k with
    | zero => simpa using ⟨hoff, hr⟩
    | succ k ih =>
      rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
      exact ⟨h_loc_8000 _ ih.1, mul_mem (h_loc_8925 m) ih.2⟩
  have hchain := (h_le_3895 d V ε S u).2 r hr hoff
  have hconj : ∀ g h, g ∈ fg_adjoin_and_is_transcendence_basis S → uniform_polynomial_criterion ε S u g → h ∈ fg_adjoin_and_is_transcendence_basis S → uniform_polynomial_criterion ε S u h → ∀ n : ℤ,
      paired_branch_step ε u (card_le_of_derivative_lower_bound S ^ n) = u → exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ n * g))
        (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ n * h)) = exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u g) (exists_real_invertible_intertwiner ε u h) :=
    fun g h hg h_ne_zero_940 hh h_le_5712 n hn => ((h_le_3895 d V ε S u).2 h hh h_le_5712).2.2.2.2 g hg h_ne_zero_940 n u hn
  have ten_101 : ∀ k : ℕ, card_le_of_derivative_lower_bound S ^ (m * (k + 1)) * r = card_le_of_derivative_lower_bound S ^ (m : ℤ) * (card_le_of_derivative_lower_bound S ^ (m * k) * r) := by
    intro k
    rw [zpow_natCast, ← mul_assoc, ← pow_add, show m + m * k = m * (k + 1) by ring]
  have exists_square_parameter_configuration : ∀ k : ℕ, exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ (m * k) * r))
      (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ (m * (k + 1)) * r)) = exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u r) (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ m * r)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ten_101 k, ten_101 (k + 1), hconj _ _ (h_loc_11490 k).2 (h_loc_11490 k).1 (h_loc_11490 (k + 1)).2 (h_loc_11490 (k + 1)).1 _ h_loc_15607, ih]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hchain.2.2.2.1 r)
  have h_le_8549 := hN (m * (N + 1)) (by nlinarith)
  have hr1 : exists_real_invertible_intertwiner ε u r ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, intertwiner_one_1 hW ε] at this
  have h_ne_48 : exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ m * r) ≠ 1 := by
    have := h_loc_8000 r hoff 0
    rwa [zpow_zero, intertwiner_one_1 hW ε] at this
  have hlo_120 : exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ m * r)) (exists_real_invertible_intertwiner ε u r) = 1 := by
    rcases (transversal_bounds hC (exists_real_invertible_intertwiner ε u r) (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ m * r))) with ⟨hb1, hb2⟩
    by_cases hs1 : exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u r) (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ m * r)) = 1
    · exfalso
      have szp_100 : ∀ k : ℕ, exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u r) (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ (m * (k + 1)) * r)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hs1
        | succ k ih => exact transversal_relation_transitive hC ih ((exists_square_parameter_configuration (k + 1)).trans hs1)
      have := szp_100 N
      rw [transversal_antisymm hC, h_le_8549] at this
      omega
    by_cases hs0 : exists_involution_transversal set_pow_induction_1 (exists_real_invertible_intertwiner ε u r) (exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ m * r)) = 0
    · exfalso
      have heq : exists_real_invertible_intertwiner ε u r = exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ m * r) := by
        by_contra eva_108
        rcases (hC d).unit _ _ hr1 h_ne_48 eva_108 with h | h <;> omega
      have szp_100 : ∀ k : ℕ, exists_real_invertible_intertwiner ε u (card_le_of_derivative_lower_bound S ^ (m * k) * r) = exists_real_invertible_intertwiner ε u r := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
          have := intertwiner_congr_mul hW ε u (card_le_of_derivative_lower_bound S ^ m) _ _ 1 hcu ih
          rw [mul_one, mul_one] at this
          rw [this, heq]
      rw [szp_100, group_pairing_self hC] at h_le_8549
      omega
    rw [transversal_antisymm hC]
    omega
  have h_mem_847 := (hchain.2.2.1 m hm0).2
  have h_loc_5323 := transversal_relation_transitive hC hlo_120 h_mem_847
  have hfin := hconj (card_le_of_derivative_lower_bound S ^ m * r) (r * card_le_of_derivative_lower_bound S ^ m) (mul_mem (h_loc_8925 m) hr) (h_loc_8000 r hoff)
    (mul_mem hr (h_loc_8925 m)) h_loc_177 (-(m : ℤ)) (by rw [zpow_neg, zpow_natCast]; exact h_loc_22841)
  rw [zpow_neg, zpow_natCast, inv_mul_cancel_left, ← mul_assoc] at hfin
  rw [hfin]
  exact h_loc_5323

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.FintypeFinset
