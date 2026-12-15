module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1

namespace EffectiveForm_1

def size_parameter (m : ℕ) : ℕ := (m + 2) ^ ((m + 2) ^ (m + 2))

theorem le_size_parameter (m : ℕ) : m ≤ size_parameter m :=
  calc m ≤ m + 2 := by omega
    _ ≤ (m + 2) ^ ((m + 2) ^ (m + 2)) := Nat.le_self_pow (pow_pos (by omega) _).ne' _

def iterate_bound (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (G (size_parameter m)))

def growth_step (G : ℕ → ℕ) (m : ℕ) : ℕ := 8 * (m + 1) ^ 3 * (iterate_bound G m + 1)

def iterate_growth_size_bound (G : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (m d : ℕ) : ℕ :=
  4 * (m + 1) ^ 3 * (iterate_bound G m + 1) * (C (growth_step G m) d + (iterate_bound G m + m + 2) ^ 2 * (d + 1))

def local_reconstruction_weight (g : ℕ) : ℕ := (g + 2) ^ 2

def iterated_growth (G : ℕ → ℕ) (m : ℕ) : ℕ := G (growth_step G m) + G (max (size_parameter m) (G (size_parameter m)))

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
