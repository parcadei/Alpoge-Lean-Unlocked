import P.Count_M51156
import P.TowerMonoRight_M64282

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 w_arith.V.number_field_polynomial_2 NaturalArithmetic

namespace iterated_growth_le_depth_size

theorem pow_log_succ_le_sq {a b L : ℕ} (hb : b + 2 ≤ size L) : finrank_span_aeval_le a b + 2 ≤ size (L + (10 ^ 5 * (a + 1) + 1)) := by
  rw [finrank_span_aeval_le]
  generalize 10 ^ 5 * (a + 1) = E
  change b + 2 ≤ 2 ^ 2 ^ L at hb
  change (b + 2) ^ 2 ^ E + 2 ≤ 2 ^ 2 ^ (L + (E + 1))
  have h1 : (b + 2) ^ 2 ^ E ≤ 2 ^ 2 ^ (L + E) :=
    calc (b + 2) ^ 2 ^ E ≤ (2 ^ 2 ^ L) ^ 2 ^ E := Nat.pow_le_pow_left hb _
      _ = 2 ^ 2 ^ (L + E) := by rw [← pow_mul, ← pow_add]
  have h2 : 2 ≤ 2 ^ 2 ^ (L + E) := Nat.le_self_pow (by positivity) 2
  have h3 : 2 ^ 2 ^ (L + (E + 1)) = 2 ^ 2 ^ (L + E) * 2 ^ 2 ^ (L + E) := by
    rw [← pow_add, ← two_mul, ← pow_succ', Nat.add_assoc]
  rw [h3]
  generalize 2 ^ 2 ^ (L + E) = v at h1 h2 ⊢
  nlinarith

theorem iterate_le_size_add_mul {f : ℕ → ℕ} {s : ℕ} (hf : ∀ b L, b + 2 ≤ size L → f b + 2 ≤ size (L + s)) :
    ∀ (m : ℕ) {b L : ℕ}, b + 2 ≤ size L → f^[m] b + 2 ≤ size (L + m * s)
  | 0, b, L, hb => by rw [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]; exact hb
  | m + 1, b, L, hb => by
    rw [Function.iterate_succ_apply, Nat.add_mul, Nat.one_mul, Nat.add_comm (m * s) s, ← Nat.add_assoc]
    exact iterate_le_size_add_mul hf m (hf b L hb)

theorem add_two_le_size (g : ℕ) : g + 2 ≤ size g := by
  change g + 2 ≤ 2 ^ 2 ^ g
  have h1 : g < 2 ^ g := Nat.lt_two_pow_self
  have h2 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  exact (Nat.succ_le_of_lt h2).trans (Nat.pow_le_pow_right (by norm_num) h1)

end iterated_growth_le_depth_size

open iterated_growth_le_depth_size in
theorem logarithmic_height_polynomial_relation : LogarithmicHeights_1.iterated_growth_le_depth_size := by
  intro g
  generalize hK : 99 ^ 9 * (2 * (g + 1) + 1) = K
  intro G
  show ((finrank_span_aeval_le (g + 1))^[K])^[(2 * (finrank_span_aeval_le (g + 1))^[K] ((finrank_span_aeval_le (g + 1))^[K] g) + 1) *
    (finrank_span_aeval_le (g + 1))^[K] g] g ≤ size (depth g)
  rw [← Function.iterate_add_apply, ← Function.iterate_mul]
  obtain ⟨s, hs⟩ : ∃ s, 10 ^ 5 * (g + 1 + 1) + 1 = s := ⟨_, rfl⟩
  have exists_square_parameter_configuration : ∀ b L, b + 2 ≤ size L → finrank_span_aeval_le (g + 1) b + 2 ≤ size (L + s) := by
    intro b L hb
    rw [← hs]
    exact pow_log_succ_le_sq hb
  have h_loc_24253 : g + (K + K) * s + 5 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    rw [← hK, ← hs]
    nlinarith [Nat.zero_le (g * g)]
  have hg0 := add_two_le_size g
  have hP : (finrank_span_aeval_le (g + 1))^[K + K] g ≤ tower_1 2 (g + (K + K) * s) := by
    have := iterate_le_size_add_mul exists_square_parameter_configuration (K + K) hg0
    exact (by omega : (finrank_span_aeval_le (g + 1))^[K + K] g ≤ size (g + (K + K) * s))
  have hKs : K * s ≤ (K + K) * s := Nat.mul_le_mul_right s (Nat.le_add_right K K)
  have hQ : (finrank_span_aeval_le (g + 1))^[K] g ≤ tower_1 2 (g + (K + K) * s) := by
    have := iterate_le_size_add_mul exists_square_parameter_configuration K hg0
    exact (by omega : (finrank_span_aeval_le (g + 1))^[K] g ≤ size (g + K * s)).trans (tower_mono_right 2 (by omega))
  generalize (finrank_span_aeval_le (g + 1))^[K + K] g = P at hP ⊢
  generalize (finrank_span_aeval_le (g + 1))^[K] g = Q at hQ ⊢
  have h3 := iterate_le_size_add_mul exists_square_parameter_configuration (K * ((2 * P + 1) * Q)) hg0
  have h_loc_18133 : P + P ≤ tower_1 2 (g + (K + K) * s + 1) := add_le_tower_succ hP hP (by omega) (by omega)
  have h_le_2847 : 2 * P + 1 ≤ tower_1 2 (g + (K + K) * s + 2) := by
    rw [two_mul]
    exact add_one_le_tower_of_le_of_add_one_le h_loc_18133 (by omega)
  have hN : (2 * P + 1) * Q ≤ tower_1 2 (g + (K + K) * s + 3) := mul_le_tower_of_succ_le h_le_2847 hQ (by omega) (by omega)
  have hD : K * s ≤ tower_1 2 (g + (K + K) * s) := le_tower_2 (by omega)
  have h_loc_9999 : K * ((2 * P + 1) * Q) * s ≤ tower_1 2 (g + (K + K) * s + 4) := by
    rw [show K * ((2 * P + 1) * Q) * s = (2 * P + 1) * Q * (K * s) by ring]
    exact mul_le_tower_of_succ_le hN hD (by omega) (by omega)
  have h4 : g + K * ((2 * P + 1) * Q) * s ≤ tower_1 2 (10 ^ 24 * (g + 2) ^ 2) :=
    add_le_tower_succ (le_tower_2 (Nat.le_add_right g ((K + K) * s))) h_loc_9999 (by omega) (by omega)
  exact (Nat.le_add_right _ 2).trans (h3.trans (tower_mono_right 2 h4))

end w_arith.LogarithmicHeights_1
