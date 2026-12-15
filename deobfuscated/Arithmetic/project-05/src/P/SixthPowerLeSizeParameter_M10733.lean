module
public import P.LeSizeParameter_M94570

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.CotangentGenerators

private theorem sixth_power_le_size_parameter {m : ℕ} (hm : 1 ≤ m) : (m + 2) ^ 6 ≤ EffectiveForm_1.size_parameter m := by
  unfold EffectiveForm_1.size_parameter
  apply Nat.pow_le_pow_right (by omega)
  calc 6 ≤ 3 ^ 3 := by norm_num
    _ ≤ (m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem quadratic_le_size_parameter {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) :
    n * (2 * m + 4 * (m + 1) ^ 2 + n) ≤ EffectiveForm_1.size_parameter m := by
  calc n * (2 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (2 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 6 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
        Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6)]
    _ ≤ EffectiveForm_1.size_parameter m := sixth_power_le_size_parameter hm

theorem nested_bound_le_size_parameter {m n c : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) (hc : c ≤ m) :
    c * (n * (2 * m + 4 * (m + 1) ^ 2 + n) + (n + 2 * (n * (2 * m + 4 * (m + 1) ^ 2 + n)) +
      2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + c) ≤ EffectiveForm_1.size_parameter m := by
  calc c * (n * (2 * m + 4 * (m + 1) ^ 2 + n) + (n + 2 * (n * (2 * m + 4 * (m + 1) ^ 2 + n)) +
        2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + c)
      ≤ m * (m * (2 * m + 4 * (m + 1) ^ 2 + m) + (m + 2 * (m * (2 * m + 4 * (m + 1) ^ 2 + m)) +
        2 * (4 * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 + m + 1) + 1 + m) := by gcongr
    _ ≤ (m + 2) ^ 6 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
        Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6)]
    _ ≤ EffectiveForm_1.size_parameter m := sixth_power_le_size_parameter hm

end Corollaries_1.GeneratedCotangent_1.CotangentGenerators
