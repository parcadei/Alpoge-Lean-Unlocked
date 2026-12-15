module
public import P.PairedIntegralsEqDiagonal_M72369
public import P.Jump_M35996

@[expose] public section

namespace w_arith.V.EffectiveHeightBounds
open w_arith.V.EffectiveForm_1

namespace evaluation_height_bound_1

private theorem le_inductive_bound {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : G b ≤ exists_uniform_bound_of_induction G b := by
  simpa [exists_uniform_bound_of_induction] using hG.iterate_jump_le_add 0 (4 * b + 8) b

private theorem uniform_bound_monotone {G : ℕ → ℕ} (hG : Num_100 G) : Monotone (exists_uniform_bound_of_induction G) := by
  intro b b' hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  calc jump_1^[4 * b + 8] G b ≤ jump_1^[4 * b + 8] G (b + k) := (hG.prime_power_window_iterate_jump_1 _).1 hb
    _ ≤ jump_1^[4 * b + 8 + 4 * k] G (b + k) := hG.iterate_jump_le_add _ _ _
    _ = exists_uniform_bound_of_induction G (b + k) := by rw [exists_uniform_bound_of_induction, show 4 * b + 8 + 4 * k = 4 * (b + k) + 8 by ring]

private theorem uniform_bound_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) : Num_100 (exists_uniform_bound_of_induction G) :=
  ⟨uniform_bound_monotone hG, fun b => (hG.2 b).trans (le_inductive_bound hG b)⟩

private theorem iterated_jump_le_uniform_bound {G : ℕ → ℕ} (hG : Num_100 G) {s b : ℕ} (qua_113 : s ≤ b) :
    (jump_1^[4 * s + 4] G)^[3] b ≤ exists_uniform_bound_of_induction G b := by
  have hH := hG.prime_power_window_iterate_jump_1 (4 * s + 4)
  calc (jump_1^[4 * s + 4] G)^[3] b ≤ jump_1 (jump_1^[4 * s + 4] G) b :=
        hH.iterate_le_jump_2 (le_trans (by omega) (hH.add_le_iterate_succ_of_le_iterate_2 99 b))
    _ = jump_1^[4 * s + 5] G b := by rw [← Function.iterate_succ_apply' jump_1]
    _ ≤ jump_1^[4 * s + 5 + (4 * (b - s) + 3)] G b := hG.iterate_jump_le_add _ _ _
    _ = exists_uniform_bound_of_induction G b := by rw [exists_uniform_bound_of_induction, show 4 * s + 5 + (4 * (b - s) + 3) = 4 * b + 8 by omega]

end evaluation_height_bound_1

open evaluation_height_bound_1 in
theorem evaluation_height_estimate : evaluation_height_bound_1 := by
  intro h_loc_13884 G hG
  refine ⟨uniform_bound_prime_power_window hG, le_inductive_bound hG, fun h_loc_18598 G' hG' => ?_⟩
  intro X E Φ g J _ h_loc_9909 h_loc_21587
  have hs : X.s ≤ g := by have := h_loc_9909.1.card_le; omega
  refine h_loc_18598 X.s X E Φ g J le_rfl ?_ h_loc_21587
  refine h_loc_13884 (jump_1^[4 * X.s + 4] G) G' X g g 0 J (hG.prime_power_window_iterate_jump_1 _) le_rfl (by simp) (fun b hb => ?_) h_loc_9909
  exact (iterated_jump_le_uniform_bound hG (hs.trans hb)).trans (hG' b)

end w_arith.V.EffectiveHeightBounds
