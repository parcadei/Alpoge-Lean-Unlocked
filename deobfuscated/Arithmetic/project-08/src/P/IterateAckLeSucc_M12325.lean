import P.StableLiftFamilySucc_M78429
import P.HeightBoundOfDegreewiseEstimate_M26213

namespace w_arith.V.EffectiveForm_1
open w_arith.E w_arith.E.finite_set_log_bound AbcStatement_1

theorem iterate_ack_le_succ (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem eight_mul_pow_le_ack_add {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem jump_le_iterate_ack {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump_1 G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact iterate_ack_le_succ m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := eight_mul_pow_le_ack_add (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := eight_mul_pow_le_ack_add (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem iterate_jump_le_ack {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump_1^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact jump_le_iterate_ack (by omega) ih b

theorem tower_le_ack (h y : ℕ) : tower_1 h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (iterate_ack_le_succ 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', tower_1]
    have h₁ := eight_mul_pow_le_ack_add le_rfl (tower_1 h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (tower_1 h y)
    omega

theorem filtered_model_lift_base (k : ℕ) : rooted_direction_relation 6 (k + 20) 170 (baseBound_1 constantZero_1 blockSize_1 k) := by
  have hy : 20 ≤ k + 20 := by omega
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → rooted_direction_relation h (k + 20) 0 j := fun hj =>
    filtered_model_lift_of_le_pow (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), (constantZero_1 (blockSize_1 j) + 1) * (blockSize_1 j + 1) ≤ 2 ^ 2 ^ tower_1 6 (k + 20 + 164) := by
    intro j hj
    have hs : rooted_direction_relation 0 (k + 20) 30 (blockSize_1 j) := filtered_model_lift_block hy (small (by have := Finset.mem_range.1 hj; omega))
    have hB := (filtered_model_lift_zero (le_add_right hy) hs.prime_condition_change_point).filtered_model_lift_add
    exact ((hB.add (small (by omega))).mul (hs.up.up.up.up.up.up.add (small (by omega)))).mono (by decide)
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have height_bound_prod : rooted_direction_relation 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show rooted_direction_relation 6 (k + 20) 164 (2 ^ 2 ^ tower_1 6 (k + 20 + 164)) from le_rfl)).hei_100 hsum
  exact ((((small le_rfl).compare_scaled_points (small (h := 5) le_rfl))).add height_bound_prod).mono (by decide)

theorem base_bound_le_ack_iterate (k : ℕ) : baseBound_1 constantZero_1 blockSize_1 k ≤ (ack 4)^[5] k := by
  refine le_trans (filtered_model_lift_base k) (le_trans (tower_le_ack 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := eight_mul_pow_le_ack_add (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

theorem vojta_bound_le_ack (g : ℕ) : vojtaBound_1 constantZero_1 blockSize_1 g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  exact (iterate_jump_le_ack base_bound_le_ack_iterate 7 g).trans (iterate_ack_le_succ 11 5 g)

theorem stable_lift_of_block_size (base : iterate_field_degree_condition) (next : effective_coset_condition_4) (size : effective_bound_condition_9) (gate : effective_faltings_coset_bound) (step : coset_growth_of_stable_lifts)
    (exists_supported_symplectic_reduction : effective_faltings_coset_bound_transfer) (independence_bounds_of_model_lifting_jump : uniform_faltings_coset_bound) {B blockSize_1 : ℕ → ℕ} (curve_equation_bounds : polynomial_bound_condition B) (pass : block_size_condition blockSize_1) :
    StableLiftFamily (vojtaBound_1 B blockSize_1) coset_bound_condition := by
  obtain ⟨h₀, hc⟩ := base B blockSize_1 curve_equation_bounds pass
  unfold vojtaBound_1
  generalize baseBound_1 B blockSize_1 = G at h₀ hc
  have mid : ∀ i j, theta_locus_at j (jump_1^[i] G) (jump_1^[j + i] G) := fun i j =>
    ⟨h₀.prime_power_window_iterate_jump_1 i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : coset_growth_condition (jump_1^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : effective_faltings_coset_bound_candidate (jump_1^[4] G) := next _ _ (theta_locus_at.lift (i := 0) ⟨h₀, h₀.iterate_jump_le_add 1 3⟩)
  exact fun _ hG => independence_bounds_of_model_lifting_jump _ _ ⟨h₀.prime_power_window_iterate_jump_1 6, fun b => ((mid 6 1).2 b).trans (hG b)⟩
    (fun _ h => size _ _ ⟨h₀, fun b => (h₀.iterate_jump_le_add 3 3 b).trans (h b)⟩)
    fun _ h => exists_supported_symplectic_reduction _ _ ⟨h₀.prime_power_window_iterate_jump_1 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end w_arith.V.EffectiveForm_1
