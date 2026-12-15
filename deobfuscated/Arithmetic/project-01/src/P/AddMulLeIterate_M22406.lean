import P.SplitSystemBounds_M61294

namespace w_arith.FixedDegree_1
open Fintype (card)
open PolynomialSubstitution_12 (polynomial_index_family)

namespace split_system_polynomial_image_condition

theorem cardinality_polynomial_bound (s r : ℕ) (φ : Type) [Fintype φ] :
    card (polynomial_index_family s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [polynomial_index_family, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem succ_mul_le_prime_power_window {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem add_mul_le_iterate {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end split_system_polynomial_image_condition

theorem polynomial_image_property : split_system_polynomial_image_condition := by
  intro s r φ _
  rw [split_system_polynomial_image_condition.cardinality_polynomial_bound]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := split_system_polynomial_image_condition.succ_mul_le_prime_power_window (n := s + r) hs
  have h2 := split_system_polynomial_image_condition.add_mul_le_iterate (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end w_arith.FixedDegree_1
