import Mathlib

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

def rational_configuration_complexity (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def uniformization_size_bound (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + rational_configuration_complexity D R A.factorial

def int_matrix_family_bound {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  uniformization_size_bound (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
