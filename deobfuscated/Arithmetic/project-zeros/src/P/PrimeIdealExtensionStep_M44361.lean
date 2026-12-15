module

public import Mathlib

@[expose] public section

open Finset Filter Topology Polynomial

namespace Ari_102.FinitePolynomialFamilies

def prime_ideal_extension_step {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem fin_three_cast_injective_1 {N : ℕ} : Function.Injective (prime_ideal_extension_step (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

noncomputable def polynomial_growth_and_local_extension {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ prime_ideal_extension_step j

theorem lagrange_eval_eq_kronecker {N : ℕ} (j k : Fin N) : (polynomial_growth_and_local_extension j).eval (prime_ideal_extension_step k) = if j = k then 1 else 0 := by
  split_ifs with h
  · exact h ▸ Lagrange.eval_basis_self fin_three_cast_injective_1.injOn (mem_univ j)
  · exact Lagrange.eval_basis_of_ne h (mem_univ k)

theorem nat_degree_interpolation_sum_le_card {N : ℕ} (j : Fin N) : (polynomial_growth_and_local_extension j).natDegree ≤ N := by
  rw [polynomial_growth_and_local_extension, Lagrange.natDegree_basis fin_three_cast_injective_1.injOn (mem_univ j)]
  simp

theorem coefficient_interpolation_formula {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (polynomial_growth_and_local_extension ρ).coeff k * p.eval (prime_ideal_extension_step ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate fin_three_cast_injective_1.injOn hd]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  exact sum_congr rfl fun ρ _ => (coeff_C_mul _).trans (mul_comm _ _)

theorem sum_lagrange_coeff_mul_pow {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (polynomial_growth_and_local_extension ρ).coeff k * prime_ideal_extension_step ρ ^ m = if k = m then 1 else 0 := by
  simpa [coeff_X_pow] using
    (coefficient_interpolation_formula (X ^ m : ℚ[X]) (by rwa [natDegree_X_pow]) k).symm

theorem le_of_all_nat_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hab))] at hn
  nlinarith [h n]

theorem le_of_linear_le_add_log_1 {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  have h_loc_9608 : 0 ≤ G * D := mul_nonneg hG D.cast_nonneg
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, h_arg_12630⟩ : ∃ δ > 0, G * D * δ ≤ η :=
    ⟨η / (G * D + 1), div_pos hη (by linarith), by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith⟩
  have key : ∀ n : ℕ, n * a ≤ n * (b + G * D * δ) + G * (δ - Real.log δ) := by
    intro n
    have hl := Real.log_le_sub_one_of_pos (mul_pos hδ (by positivity : (0 : ℝ) < D * n + 1))
    rw [Real.log_mul hδ.ne' (by positivity)] at hl
    nlinarith [h n, mul_le_mul_of_nonneg_left hl hG]
  linarith [le_of_all_nat_mul_le_add key]

end Ari_102.FinitePolynomialFamilies
