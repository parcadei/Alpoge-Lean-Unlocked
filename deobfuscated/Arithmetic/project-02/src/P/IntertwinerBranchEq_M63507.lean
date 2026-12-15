import P.ModelLiftingPrinciples_M72197

open Equiv Equiv.Perm Function Finset w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.bou_100.FiniteIndexOrder

section Basic
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

theorem paired_branch_step_mul_1 (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε w (g * h) = paired_branch_step ε (paired_branch_step ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).1

theorem intertwiner_cocycle_1 (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε w (g * h) = exists_real_invertible_intertwiner ε w g * exists_real_invertible_intertwiner ε (paired_branch_step ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).2

theorem paired_branch_step_one (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (w : V) : paired_branch_step ε w 1 = w := (hW d V ε w).2.1

theorem intertwiner_one_2 (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (w : V) : exists_real_invertible_intertwiner ε w 1 = 1 := (hW d V ε w).2.2.1

theorem intertwiner_branch_eq (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (w : V) (g : Order.DirectionalValuationData (d + 2)) :
    paired_branch_step ε w (exists_real_invertible_intertwiner ε w g) = paired_branch_step ε w g := ((hW d V ε w).2.2.2.2 g).2.1

noncomputable def paired_branch_perm (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (g : Order.DirectionalValuationData (d + 2)) : Perm V where
  toFun w := paired_branch_step ε w g
  invFun w := paired_branch_step ε w g⁻¹
  left_inv w := by
    show paired_branch_step ε (paired_branch_step ε w g) g⁻¹ = w
    rw [← paired_branch_step_mul_1 hW, mul_inv_cancel, paired_branch_step_one hW]
  right_inv w := by
    show paired_branch_step ε (paired_branch_step ε w g⁻¹) g = w
    rw [← paired_branch_step_mul_1 hW, inv_mul_cancel, paired_branch_step_one hW]

theorem branch_perm_apply (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (g : Order.DirectionalValuationData (d + 2)) (w : V) :
    paired_branch_perm hW ε g w = paired_branch_step ε w g := rfl

theorem paired_branch_perm_pow (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (g : Order.DirectionalValuationData (d + 2)) (n : ℕ) (w : V) :
    (paired_branch_perm hW ε g ^ n) w = paired_branch_step ε w (g ^ n) := by
  induction n generalizing w with
  | zero => simp [paired_branch_step_one hW]
  | succ n ih => rw [pow_succ, Perm.mul_apply, ih, branch_perm_apply, ← paired_branch_step_mul_1 hW, ← pow_succ']

theorem paired_branch_perm_iterate (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (g : Order.DirectionalValuationData (d + 2)) (n : ℕ)
    (w : V) : (paired_branch_perm hW ε g)^[n] w = paired_branch_step ε w (g ^ n) := by
  rw [Equiv.Perm.iterate_eq_pow, paired_branch_perm_pow]

theorem paired_branch_perm_zpow_apply (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (g : Order.DirectionalValuationData (d + 2)) (n : ℤ) (w : V) :
    (paired_branch_perm hW ε g ^ n) w = paired_branch_step ε w (g ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, paired_branch_perm_pow]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Perm.inv_eq_iff_eq, paired_branch_perm_pow, ← paired_branch_step_mul_1 hW, inv_mul_cancel,
      paired_branch_step_one hW]

theorem intertwiner_pow (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (g : Order.DirectionalValuationData (d + 2)) (w : V)
    (h : paired_branch_step ε w g = w) (n : ℕ) : exists_real_invertible_intertwiner ε w (g ^ n) = exists_real_invertible_intertwiner ε w g ^ n := by
  induction n with
  | zero => simp [intertwiner_one_2 hW]
  | succ n ih =>
    have hd : paired_branch_step ε w (g ^ n) = w := by
      rw [← paired_branch_perm_pow hW]
      exact Perm.pow_apply_eq_self_of_apply_eq_self h n
    rw [pow_succ, intertwiner_cocycle_1 hW, ih, hd, pow_succ]

theorem index_weight_empty : card_le_of_derivative_lower_bound (∅ : Finset (Fin (d + 2))) = 1 := by
  simp [card_le_of_derivative_lower_bound, exists_eventual_affine_exponent]

theorem filter_eq_of_skipped_color {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    ∀ l : List (Fin (d + 2)), l.Pairwise (· ≤ ·) →
      l.filter (· ∈ ({j | col j < t + 1} : Finset (Fin (d + 2)))) =
        l.filter (· ∈ ({j | col j < t} : Finset (Fin (d + 2)))) ++
          l.filter (· ∈ ({j | col j = t} : Finset (Fin (d + 2)))) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    have has_independent_restrictions : ∀ b ∈ l, col a ≤ col b := fun b hb => hcol (hp.1 b hb)
    have ih := ih hp.2
    simp only [List.filter_cons, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Nat.lt_succ_iff] at ih ⊢
    by_cases h1 : col a < t
    · simp [h1, h1.le, Nat.ne_of_lt h1, ih]
    · by_cases h2 : col a = t
      · have hnil : l.filter (fun j => decide (col j < t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have := has_independent_restrictions b hb
          simp
          omega
        simp [h2, ih, hnil]
      · have h3 : ¬col a ≤ t := by omega
        simp [h1, h2, h3, ih]

theorem index_weight_lt_succ {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    card_le_of_derivative_lower_bound ({j | col j < t + 1} : Finset (Fin (d + 2))) =
      card_le_of_derivative_lower_bound ({j | col j < t} : Finset (Fin (d + 2))) * card_le_of_derivative_lower_bound ({j | col j = t} : Finset (Fin (d + 2))) := by
  unfold card_le_of_derivative_lower_bound
  rw [filter_eq_of_skipped_color hcol t _ (List.pairwise_le_finRange _)]
  simp [exists_eventual_affine_exponent]

theorem filtered_columns_eq_univ_of_lt {col : Fin (d + 2) → ℕ} {T : ℕ} (hT : ∀ j, col j < T) :
    card_le_of_derivative_lower_bound ({j | col j < T} : Finset (Fin (d + 2))) = card_le_of_derivative_lower_bound univ := by
  have h : ({j | col j < T} : Finset (Fin (d + 2))) = univ := by
    ext j
    simp [hT j]
  rw [h]

theorem card_le_of_period (hW : finite_norm_bound_2) {ε : Fin (d + 2) → Sym2 V} (hr : edge_family_condition ε) (u : V) (n : ℕ)
    (hn : 0 < n) (h : paired_branch_step ε u (card_le_of_derivative_lower_bound univ ^ n) = u) : Fintype.card V ≤ n := by
  classical
  have hp : IsPeriodicPt (paired_branch_perm hW ε (card_le_of_derivative_lower_bound univ)) n u := by
    show _ = _
    rw [paired_branch_perm_iterate]
    exact h
  have hsub : (univ : Finset V) ⊆ (range n).image (fun m => (paired_branch_perm hW ε (card_le_of_derivative_lower_bound univ))^[m] u) := by
    intro x _
    obtain ⟨m, hm⟩ := hr.2 u x
    rw [mem_image]
    exact ⟨m % n, mem_range.2 (Nat.mod_lt _ hn), by rw [hp.iterate_mod_apply, paired_branch_perm_iterate, hm]⟩
  rw [← card_univ]
  exact (card_le_card hsub).trans (card_image_le.trans (card_range n).le)

theorem not_closed_of_not_closed (hW : finite_norm_bound_2) {ε : Fin (d + 2) → Sym2 V} (hr : edge_family_condition ε) {v : V}
    (wed_100 : ¬Closed_1 ε univ v) (w : V) : ¬Closed_1 ε univ w := by
  rintro ⟨m, hm, h_loc_11417⟩
  obtain ⟨n, rfl⟩ := hr.2 v w
  set δ : Order.DirectionalValuationData (d + 2) := card_le_of_derivative_lower_bound univ
  set τ := paired_branch_perm hW ε δ
  have hw : paired_branch_step ε (paired_branch_step ε v (δ ^ n)) (δ ^ m) = paired_branch_step ε v (δ ^ n) := by
    rw [← intertwiner_branch_eq hW, h_loc_11417, paired_branch_step_one hW]
  have hv' : paired_branch_step ε v (δ ^ m) = v := by
    rw [← paired_branch_perm_pow hW, ← paired_branch_perm_pow hW, ← Perm.mul_apply, ← pow_add, Nat.add_comm m n, pow_add,
      Perm.mul_apply] at hw
    rw [← paired_branch_perm_pow hW]
    exact (τ ^ n).injective hw
  have h1 : exists_real_invertible_intertwiner ε v (δ ^ (n + m)) = exists_real_invertible_intertwiner ε v (δ ^ n) := by
    rw [pow_add, intertwiner_cocycle_1 hW, h_loc_11417, mul_one]
  have h2 : exists_real_invertible_intertwiner ε v (δ ^ (n + m)) = exists_real_invertible_intertwiner ε v (δ ^ m) * exists_real_invertible_intertwiner ε v (δ ^ n) := by
    rw [Nat.add_comm n m, pow_add, intertwiner_cocycle_1 hW, hv']
  have h3 : exists_real_invertible_intertwiner ε v (δ ^ m) = 1 := mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)
  exact wed_100 ⟨m, hm, h3⟩

theorem closed_paired_branch_step (hW : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V)
    (h : Closed_1 ε S w) : Closed_1 ε S (paired_branch_step ε w (card_le_of_derivative_lower_bound S)) := by
  obtain ⟨n, hn, h_loc_11417⟩ := h
  refine ⟨n, hn, ?_⟩
  have hd : paired_branch_step ε w (card_le_of_derivative_lower_bound S ^ n) = w := by rw [← intertwiner_branch_eq hW, h_loc_11417, paired_branch_step_one hW]
  have h1 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (n + 1)) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) := by
    rw [pow_succ, intertwiner_cocycle_1 hW, h_loc_11417, hd, one_mul]
  have h2 : exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S ^ (n + 1)) = exists_real_invertible_intertwiner ε w (card_le_of_derivative_lower_bound S) * exists_real_invertible_intertwiner ε (paired_branch_step ε w (card_le_of_derivative_lower_bound S)) (card_le_of_derivative_lower_bound S ^ n) := by
    rw [pow_succ', intertwiner_cocycle_1 hW]
  exact mul_left_cancel ((h2.symm.trans h1).trans (mul_one _).symm)

end Basic

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.bou_100.FiniteIndexOrder
