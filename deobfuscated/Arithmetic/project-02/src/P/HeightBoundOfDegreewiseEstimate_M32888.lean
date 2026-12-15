module
public import P.Jump_M35996

@[expose] public section

namespace w_arith.scalar_extension_condition_1

private theorem nat_card_le_of_finite_case {γ : Type*} {n : ℕ} (H : Finite γ → Nat.card γ ≤ n) : Nat.card γ ≤ n := by
  rcases finite_or_infinite γ with hγ | hγ
  · exact H hγ
  · rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le n

end w_arith.scalar_extension_condition_1

namespace w_arith.V.EffectiveForm_1.Num_100
variable {G f : ℕ → ℕ} (h : Num_100 G) {i b x y : ℕ}
include h

theorem hei_100 (i : ℕ) (hx : x ≤ b) : x ≤ G^[i] b := hx.trans (h.le_iterate_of_growth i b)

theorem le_iterate_add_of_le_iterate {j : ℕ} (hx : x ≤ G^[j] (G^[i] b)) : x ≤ G^[j + i] b :=
  h.up (by rwa [Function.iterate_add_apply]) le_rfl

theorem one_le_log_norm_discr_sum : 1 ≤ G^[i + 1] b := by have := h.add_le_iterate_succ_of_le_iterate_2 (i + 1) b; omega

theorem exists_uniform_auxiliary_threshold (hx : x ≤ 1000) : x ≤ G^[i + 2] b := h.up (hx.trans (h.thousand_le_majorant b)) (by omega)

theorem step_succ_le_step (hx : x ≤ G^[i] b) : x + 1 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; have := h.add_two_le_majorant_1 (G^[i] b); omega

theorem functional_sub_le_of_replacement (hx : x ≤ G^[i] b) : x - y ≤ G^[i] b := h.up ((Nat.sub_le x y).trans hx) le_rfl

theorem bound_of_disjoint_prime_supports {α : Type*} {s : Finset α} {u : α → ℕ} (hs : s.card ≤ G^[i] b) (hu : ∀ a ∈ s, u a ≤ G^[i] b) :
    ∑ a ∈ s, u a ≤ G^[i + 1] b := by
  refine (Finset.sum_le_card_nsmul s u _ hu).trans ?_
  rw [smul_eq_mul]
  exact h.mat_101 hs le_rfl

theorem card_range_le_1 {n : ℕ} (hn : n ≤ G^[i] b) : (Finset.range n).card ≤ G^[i] b := by
  rw [Finset.card_range]; exact h.up hn le_rfl

theorem univ_card_le_iterate {α : Type*} [Fintype α] (hα : Nat.card α ≤ G^[i] b) :
    (Finset.univ : Finset α).card ≤ G^[i] b := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact h.up hα le_rfl

section Card
variable {α β : Type*}

theorem card_fin_le_iterate {n : ℕ} (hn : n ≤ G^[i] b) : Nat.card (Fin n) ≤ G^[i] b := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact h.up hn le_rfl

theorem card_unit_le_iterate : Nat.card Unit ≤ G^[i + 1] b := by
  rw [Nat.card_unique]; exact h.one_le_log_norm_discr_sum

theorem card_bool_le_iterate : Nat.card Bool ≤ G^[i + 1] b := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool, Function.iterate_succ_apply']
  have := h.add_two_le_majorant_1 (G^[i] b); omega

theorem card_sum_le_iterate (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) : Nat.card (α ⊕ β) ≤ G^[i + 1] b :=
  w_arith.scalar_extension_condition_1.nat_card_le_of_finite_case fun _ => by
    have : Finite α := Finite.of_injective (Sum.inl : α → α ⊕ β) Sum.inl_injective
    have : Finite β := Finite.of_injective (Sum.inr : β → α ⊕ β) Sum.inr_injective
    rw [Nat.card_sum]; exact h.lev_100 hα hβ

theorem card_prod_finset_le (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) : Nat.card (α × β) ≤ G^[i + 1] b := by
  rw [Nat.card_prod]; exact h.mat_101 hα hβ

theorem card_fun_le_iterate_succ [Finite α] (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) :
    Nat.card (α → β) ≤ G^[i + 1] b := by
  rw [Nat.card_fun]; exact h.pow_le_span_bounded_monomials hβ hα

theorem card_sigma_le_iterate [Finite α] {γ : α → Type*} [∀ a, Finite (γ a)] (hα : Nat.card α ≤ G^[i] b)
    (hγ : ∀ a, Nat.card (γ a) ≤ G^[i] b) : Nat.card (Σ a, γ a) ≤ G^[i + 1] b := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma]; exact h.bound_of_disjoint_prime_supports (h.univ_card_le_iterate hα) fun a _ => hγ a

theorem card_subtype_le_iterate [Finite α] (p : α → Prop) (hα : Nat.card α ≤ G^[i] b) :
    Nat.card {a // p a} ≤ G^[i] b :=
  h.up ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hα) le_rfl

theorem card_set_le_iterate [Finite α] (hα : Nat.card α ≤ G^[i] b) : Nat.card (Set α) ≤ G^[i + 1] b := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card]
  exact h.two_pow_succ_le_of_scale_separation hα

theorem card_finset_le_iterate [Finite α] (hα : Nat.card α ≤ G^[i] b) : Nat.card (Finset α) ≤ G^[i + 1] b := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_finset, ← Nat.card_eq_fintype_card]
  exact h.two_pow_succ_le_of_scale_separation hα

theorem card_le_iterate_of_injective [Finite β] {u : α → β} (hu : Function.Injective u) (hβ : Nat.card β ≤ G^[i] b) :
    Nat.card α ≤ G^[i] b :=
  h.up ((Nat.card_le_card_of_injective u hu).trans hβ) le_rfl

end Card

section Real
variable {r r' : ℝ}

theorem ceil_size_bounds (hr : r ≤ (G^[i] b : ℕ)) : ⌈r⌉₊ ≤ G^[i] b := h.up (Nat.ceil_le.mpr hr) le_rfl

theorem succ_le_pow_of_two_le (hx : x ≤ G^[i] b) : (x : ℝ) ≤ (G^[i] b : ℕ) := Nat.cast_le.mpr (h.up hx le_rfl)

theorem real_comp_embedding {j : ℕ} (hr : r ≤ (G^[i] b : ℕ)) (hij : i ≤ j) : r ≤ (G^[j] b : ℕ) :=
  hr.trans (Nat.cast_le.mpr (h.iterate_le_size_add_mul hij le_rfl))

theorem add_le_iterate_succ_of_le_of_le (hr : r ≤ (G^[i] b : ℕ)) (hr' : r' ≤ (G^[i] b : ℕ)) : r + r' ≤ (G^[i + 1] b : ℕ) := by
  have := Nat.cast_le (α := ℝ) |>.mpr (h.lev_100 (le_refl (G^[i] b)) (le_refl (G^[i] b)))
  push_cast at this
  linarith

theorem mul_le_next_iterate (hr : r ≤ (G^[i] b : ℕ)) (hr' : r' ≤ (G^[i] b : ℕ)) (h₀ : 0 ≤ r') :
    r * r' ≤ (G^[i + 1] b : ℕ) := by
  have := Nat.cast_le (α := ℝ) |>.mpr (h.mat_101 (le_refl (G^[i] b)) (le_refl (G^[i] b)))
  push_cast at this
  calc r * r' ≤ (G^[i] b : ℕ) * r' := mul_le_mul_of_nonneg_right hr h₀
    _ ≤ (G^[i] b : ℕ) * (G^[i] b : ℕ) := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
    _ ≤ _ := this

end Real

end w_arith.V.EffectiveForm_1.Num_100
