module
public import P.HeightBoundOfDegreewiseEstimate_M32888

@[expose] public section

namespace w_arith.V.EffectiveForm_1.Num_100
variable {G : ℕ → ℕ} (h : Num_100 G) {i k l n b x : ℕ}
include h

theorem le_jump_iterate_of_le (hx : x ≤ EffectiveForm_1.jump_1^[k] G b) (exists_compatible_local_transform : k ≤ l) : x ≤ EffectiveForm_1.jump_1^[l] G b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le exists_compatible_local_transform
  exact hx.trans (h.iterate_jump_le_add k j b)

theorem le_iterate_jump_succ (exists_compatible_local_transform : k ≤ l) (hx : x ≤ EffectiveForm_1.jump_1^[k] G ((EffectiveForm_1.jump_1^[l] G)^[i] b)) : x ≤ (EffectiveForm_1.jump_1^[l] G)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.le_jump_iterate_of_le hx exists_compatible_local_transform

theorem le_jump_of_le_iterate (hn : n ≤ 10 ^ 9) (hx : x ≤ G^[n] b) : x ≤ EffectiveForm_1.jump_1 G b :=
  hx.trans (h.iterate_le_jump_2 (hn.trans (h.up (h.third_iterate_lower_bound b) (by norm_num))))

theorem le_jump_succ_of_le_iterate (hn : n ≤ 10 ^ 9) (hx : x ≤ (EffectiveForm_1.jump_1^[k] G)^[n] b) : x ≤ EffectiveForm_1.jump_1^[k + 1] G b := by
  rw [Function.iterate_succ_apply']
  exact (h.prime_power_window_iterate_jump_1 k).le_jump_of_le_iterate hn hx

theorem le_iterate_jump (k : ℕ) (hx : x ≤ b) : x ≤ EffectiveForm_1.jump_1^[k] G b := hx.trans ((h.prime_power_window_iterate_jump_1 k).weight_lt_of_boundary_bound b).le

end w_arith.V.EffectiveForm_1.Num_100

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1

theorem computable_jump {G : ℕ → ℕ} (hG : Computable G) : Computable (jump_1 G) := by
  have exists_strip_exp_power : ∀ {n x : ℕ → ℕ}, Computable n → Computable x → Computable fun b => G^[n b] (x b) := by
    intro n x hn hx
    refine (Computable.nat_rec hn hx (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => ?_
    induction n b with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ← ih]
  exact exists_strip_exp_power (exists_strip_exp_power (Computable.const 99) Computable.id) Computable.id

theorem computable_iterated_faltings_bound {G : ℕ → ℕ} (hG : Computable G) (k : ℕ) : Computable (jump_1^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih => rw [Function.iterate_succ_apply']; exact computable_jump ih

end w_arith.scalar_extension_condition_1
