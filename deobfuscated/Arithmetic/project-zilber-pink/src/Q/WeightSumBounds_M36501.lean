module
public import Q.CoeffZeroMemWeightFiltration_M94296

@[expose] public section

namespace MultivariatePolynomial_2
namespace IntegralPolynomialTests

theorem weight_sum_bounds {δ W s M N : ℕ} (hδ : 0 < δ) (hW : 0 < W) (hs : 0 < s) (hN : N ≤ M * s)
    (h_lt_850 : δ * W ≤ 2 * N) :
    0 < ∑ i ∈ Finset.range δ, (s - i * W) ∧
      δ * N ≤ 8 * (M + 1) ^ 2 * ∑ i ∈ Finset.range δ, (s - i * W) := by
  set S := ∑ i ∈ Finset.range δ, (s - i * W)
  refine ⟨Finset.sum_pos' (fun i _ => Nat.zero_le _)
    ⟨0, Finset.mem_range.2 hδ, by simpa using hs⟩, ?_⟩
  set q := s / (2 * W)
  have hqs : q * (2 * W) ≤ s := Nat.div_mul_le_self s (2 * W)
  have hsq : s < (q + 1) * (2 * W) := by
    have h1 : 2 * W * q + s % (2 * W) = s := Nat.div_add_mod s (2 * W)
    have h2 := Nat.mod_lt s (show 0 < 2 * W by omega)
    have h3 : (q + 1) * (2 * W) = 2 * W * q + 2 * W := by ring
    omega
  have key : ∀ c, c ≤ δ → c ≤ q + 1 → c * s ≤ 2 * S := by
    intro c h_le_1425 h_loc_4405
    calc c * s = ∑ _i ∈ Finset.range c, s := by simp
      _ ≤ ∑ i ∈ Finset.range c, 2 * (s - i * W) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i ≤ q := by have := Finset.mem_range.1 hi; omega
          have h2 : 2 * (i * W) ≤ s := by linarith [Nat.mul_le_mul_right (2 * W) hi']
          omega
      _ = 2 * ∑ i ∈ Finset.range c, (s - i * W) := by rw [Finset.mul_sum]
      _ ≤ 2 * S := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.range_mono h_le_1425))
  have submodule_integrality : δ * N ≤ M * (δ * s) :=
    calc δ * N ≤ δ * (M * s) := Nat.mul_le_mul_left _ hN
      _ = M * (δ * s) := by ring
  rcases le_total δ (q + 1) with h | h
  · calc δ * N ≤ M * (2 * S) := le_trans submodule_integrality (Nat.mul_le_mul_left _ (key δ le_rfl h))
      _ = 2 * M * S := by ring
      _ ≤ 8 * (M + 1) ^ 2 * S := Nat.mul_le_mul_right _ (by nlinarith)
  · have h_le_4556 : δ ≤ 4 * M * (q + 1) := by
      have : δ * W ≤ 4 * M * (q + 1) * W := by linarith [Nat.mul_le_mul_left M hsq.le]
      exact Nat.le_of_mul_le_mul_right this hW
    calc δ * N ≤ M * (4 * M * (q + 1) * s) :=
          le_trans submodule_integrality (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h_le_4556))
      _ = 4 * M ^ 2 * ((q + 1) * s) := by ring
      _ ≤ 4 * M ^ 2 * (2 * S) := Nat.mul_le_mul_left _ (key (q + 1) h le_rfl)
      _ = 8 * M ^ 2 * S := by ring
      _ ≤ 8 * (M + 1) ^ 2 * S := Nat.mul_le_mul_right _ (by nlinarith)
end IntegralPolynomialTests
end MultivariatePolynomial_2
