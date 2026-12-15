import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace w_arith.FixedDegree_1

def growth_threshold_1 (T g : ℕ) : ℕ := T * (g + 1) + g + 4

def ring_size_bound (T g n : ℕ) : ℕ := g * (g + growth_threshold_1 T g * (n * g + g + 1) + 1)

def ring_complexity_bound (T g n len : ℕ) : ℕ :=
  ((g + n + g + growth_threshold_1 T g + 2) * (ring_size_bound T g n + 2) ^ len) ^ 10

def length_growth_bound (T g n len : ℕ) : ℕ := ring_complexity_bound T g n len ^ 3 + growth_threshold_1 T g + 2 * g + 4

theorem geometric_term_le_bound (T g n len : ℕ) {a : ℕ} (ha : a < len) :
    ring_size_bound T g n * (ring_size_bound T g n + 2) ^ a ≤ length_growth_bound T g n len := by
  unfold length_growth_bound ring_complexity_bound
  set H := ring_size_bound T g n
  set K := g + n + g + growth_threshold_1 T g + 2
  set c := (K * (H + 2) ^ len) ^ 10
  have h1 : H * (H + 2) ^ a ≤ (H + 2) ^ len :=
    calc H * (H + 2) ^ a ≤ (H + 2) * (H + 2) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (H + 2) ^ (a + 1) := by ring
      _ ≤ (H + 2) ^ len := Nat.pow_le_pow_right (by omega) ha
  have h2 : (H + 2) ^ len ≤ K * (H + 2) ^ len := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : K * (H + 2) ^ len ≤ c := Nat.le_self_pow (by norm_num) _
  have h4 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

theorem auxiliary_succ_le_bound (T g n len : ℕ) :
    ring_complexity_bound T g n len + 1 ≤ length_growth_bound T g n len := by
  unfold length_growth_bound
  have h : ring_complexity_bound T g n len ≤ ring_complexity_bound T g n len ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  omega

end w_arith.FixedDegree_1
