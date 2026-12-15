import P.Jump_M35996

namespace w_arith.NatBounds.CommonModulusApproximation_1

open w_arith.V.EffectiveForm_1

abbrev growth_condition_for_two_sequences (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ) : Prop := ∀ ⦃n x⦄, x ≤ H^[n] b → F x ≤ H^[n + c] b

abbrev iterated_growth_condition_1 (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y⦄, x ≤ H^[n] b → y ≤ H^[n] b → F x y ≤ H^[n + c] b

abbrev uniform_finite_bounds (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → F x y z ≤ H^[n + c] b

abbrev uniform_combinatorial_bound (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z u⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → u ≤ H^[n] b → F x y z u ≤ H^[n + c] b

variable {H F : ℕ → ℕ} {b n x y m : ℕ}

theorem functional_sub_le_of_replacement (hx : x ≤ m) : x - y ≤ m := (Nat.sub_le _ _).trans hx

theorem height_lower_bound_matrix_log (hx : x ≤ m) : x / y ≤ m := (Nat.div_le_self _ _).trans hx

variable (h : Num_100 H)
include h

theorem parameter_expression_le_pow (hx : x ≤ 1000) (hn : 2 ≤ n) : x ≤ H^[n] b := h.up (hx.trans (h.thousand_le_majorant b)) hn

theorem bound_of_disjoint_prime_supports (c : ℕ) (hm : m ≤ H^[n] b) (hF : ∀ i, i ≤ H^[n] b → F i ≤ H^[n + c] b) :
    ∑ i ∈ Finset.range m, F i ≤ H^[n + c + 1] b := by
  have := Finset.sum_le_card_nsmul _ F _ fun i hi => hF i ((Finset.mem_range.1 hi).le.trans hm)
  rw [Finset.card_range, smul_eq_mul] at this
  exact this.trans (h.mat_101 (h.up hm (Nat.le_add_right _ _)) le_rfl)

theorem growth_of_pointwise_le (hF : ∀ t, F t ≤ H t) : growth_condition_for_two_sequences H b 1 F := fun _ _ hx => (hF _).trans (h.apply_le_iterate_succ hx)

end w_arith.NatBounds.CommonModulusApproximation_1
