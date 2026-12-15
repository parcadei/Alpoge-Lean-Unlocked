import P.ValuativeRankOneBounds_M26280

namespace w_arith.FixedDegree_1.VariableIndex
open Fintype (card)

abbrev finite_pattern_type (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) × (Fin (s + 1) → Equiv.Perm (Fin (s + r)))

def finite_pattern_type.place_degree_bound {s r W : ℕ} (c : finite_pattern_type s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W

def finite_pattern_type.kind {s r W : ℕ} (c : finite_pattern_type s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.place_degree_bound c.2.2.2.1 = 0 then 2 else c.1

def finite_pattern_type.affine_chart_of_stalk_condition {s r W : ℕ} (c : finite_pattern_type s r W) : ValuativeRankOneBounds (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.place_degree_bound, c.2.2.2.1⟩

theorem finite_pattern_type.chart_pattern_weight_bound {s r W : ℕ} (c : finite_pattern_type s r W) : c.affine_chart_of_stalk_condition.valuation_weight_bound W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [affine_chart_of_stalk_condition, place_degree_bound]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [affine_chart_of_stalk_condition, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [place_degree_bound, h]
  · simp only [affine_chart_of_stalk_condition, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩

theorem pattern_bound_eq (s r W : ℕ) :
    card (finite_pattern_type s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) * ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [finite_pattern_type, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]

private theorem six_mul_le_four_pow (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega

theorem card_pattern_le_pow {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (finite_pattern_type s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [pattern_bound_eq]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have h_le_562 : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have abv_100 : 6 * K ≤ A ^ (2 * K - 2) :=
      (six_mul_le_four_pow K h2).trans (Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase h_le_562)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ abv_100
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega

end w_arith.FixedDegree_1.VariableIndex
