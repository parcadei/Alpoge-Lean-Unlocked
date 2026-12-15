import Mathlib

set_option autoImplicit false
namespace UniformPoints_1.RecursiveDegreeBounds
def normalized_coordinate_ratio (c : ℕ → ℕ) (δ : ℕ) : ℕ := c (δ + (c (δ + 1) + 1) * 2 + 1) + (δ + (c (δ + 1) + 1) * 2)
def norm_sq_mul_pow_le_sum_of_squares (T n : ℕ) : ℕ := 2 ^ ((T + 1) * n) * (T + 1)
theorem specializes_of_normalized_monomials {a e T : ℕ} (h : a ≤ T) (h' : e ≤ T) (n : ℕ) : 2 ^ a * (norm_sq_mul_pow_le_sum_of_squares T n + e + 1) ≤ norm_sq_mul_pow_le_sum_of_squares T (n + 1) := by
  have l : T + 1 ≤ norm_sq_mul_pow_le_sum_of_squares T n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have : norm_sq_mul_pow_le_sum_of_squares T (n + 1) = 2 ^ T * (norm_sq_mul_pow_le_sum_of_squares T n + norm_sq_mul_pow_le_sum_of_squares T n) := by unfold norm_sq_mul_pow_le_sum_of_squares; ring
  rw [this]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h) (by omega)
theorem log_quadratic_bound (c : ℕ → ℕ) (n δ : ℕ) : δ ≤ (normalized_coordinate_ratio c)^[n] δ := Function.id_le_iterate_of_id_le (f := normalized_coordinate_ratio c) (fun x => show x ≤ normalized_coordinate_ratio c x by unfold normalized_coordinate_ratio; omega) n δ
theorem norm_compare_local_sections_le {c : ℕ → ℕ} (h : Computable c) : Computable fun σ => norm_sq_mul_pow_le_sum_of_squares ((normalized_coordinate_ratio c)^[2 ^ σ + 1] (7 * σ + 2)) (2 ^ σ + 1) := by
  have ad := Primrec.nat_add.to_comp
  have mu := Primrec.nat_mul.to_comp
  have exists_uniform_valuation_bound_of_is_algebraic := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have exists_injective_matrix_extension := Computable.succ
  have m : Computable fun δ => δ + (c (δ + 1) + 1) * 2 := ad.comp .id (mu.comp (exists_injective_matrix_extension.comp (h.comp exists_injective_matrix_extension)) (.const 2))
  have p : Computable (normalized_coordinate_ratio c) := ad.comp (h.comp (exists_injective_matrix_extension.comp m)) m
  have n : Computable fun σ : ℕ => 2 ^ σ + 1 := exists_injective_matrix_extension.comp (exists_uniform_valuation_bound_of_is_algebraic.comp (.const 2) .id)
  have e : ∀ k x, Nat.rec (motive := fun _ => ℕ) x (fun _ y => normalized_coordinate_ratio c y) k = (normalized_coordinate_ratio c)^[k] x := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  have t : Computable fun σ => (normalized_coordinate_ratio c)^[2 ^ σ + 1] (7 * σ + 2) + 1 := exists_injective_matrix_extension.comp ((Computable.nat_rec n (ad.comp (mu.comp (.const 7) .id) (.const 2)) (h := fun _ q => normalized_coordinate_ratio c q.2)
    (p.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => e (2 ^ σ + 1) (7 * σ + 2))
  exact mu.comp (exists_uniform_valuation_bound_of_is_algebraic.comp (.const 2) (mu.comp t n)) t
end UniformPoints_1.RecursiveDegreeBounds
