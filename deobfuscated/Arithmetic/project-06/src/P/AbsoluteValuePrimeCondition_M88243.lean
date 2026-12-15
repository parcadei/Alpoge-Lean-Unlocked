module
public import P.ContractingGradedExpansion_M95733

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix w_arith.V.weighted_order_bound
open Fintype (card)

namespace linear_combination_bound

def place_weight (n : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (n.factorial : ℝ) fun _ => 1

theorem place_det_factor_pos (n : ℕ) (w : Option Nat.Primes) : 0 < place_weight n w := by
  cases w <;> simp [place_weight, Nat.factorial_pos]

theorem log_prime_factor_zero (n : ℕ) (q : Nat.Primes) : Real.log (place_weight n (some q)) = 0 := by
  simp [place_weight]

theorem nonarchimedean_det_le {β : Type} [Fintype β] [DecidableEq β] {A : AbsoluteValue ℚ ℝ}
    (hA : IsNonarchimedean A) {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, A (M i j) ≤ X) :
    A M.det ≤ X ^ card β := by
  rw [Matrix.det_apply]
  obtain ⟨σ, -, hσ⟩ := hA.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm β => Equiv.Perm.sign σ • ∏ i, M (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  rw [A.map_units_int_smul, A.map_prod]
  calc ∏ i, A (M (σ i) i) ≤ ∏ _i : β, X := by
        gcongr with i
        exact hX _ _
    _ = X ^ card β := by simp

theorem rational_place_det_le (hP : is_surjective_mod_prime.AbsoluteValueExtensionLaws) {β : Type} [Fintype β] [DecidableEq β] (w : Option Nat.Primes)
    {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, rational_place_norm w (M i j) ≤ X) :
    rational_place_norm w M.det ≤ place_weight (card β) w * X ^ card β := by
  have hX' : ∀ i j, is_surjective_mod_prime.exists_alg_closed_valuation_extension w (M i j) ≤ X := fun i j => by rw [hP.1]; exact hX i j
  rw [← hP.1]
  cases w with
  | none => simpa [place_weight, nsmul_eq_mul] using Matrix.det_le hX'
  | some q => simpa [place_weight] using nonarchimedean_det_le (hP.2.1 q) hX'

theorem row_mul_add {ι κ β : Type} [Fintype κ] [Fintype β] (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ)
    (C' : Matrix β κ ℚ) (C : Matrix β β ℚ) (a : β) : (C' * V + C * U) a = C' a ᵥ* V + C a ᵥ* U := by
  ext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem congruence_entry_eq_dot_product_1 {β : Type} [Fintype β] (C B : Matrix β β ℚ) (a a' : β) :
    (C * B * Cᵀ) a a' = C a ⬝ᵥ B *ᵥ C a' := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem filtered_witt_matrix_bound_1 (hP : is_surjective_mod_prime.AbsoluteValueExtensionLaws) {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {B : Matrix β β ℚ} {w : Option Nat.Primes} {s : ℝ}
    (hs : ∀ c c' y y', filtered_witt_bound w 1 x (c ᵥ* V + y ᵥ* U) → filtered_witt_bound w 1 x (c' ᵥ* V + y' ᵥ* U) →
      rational_place_norm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp s)
    {C' : Matrix β κ ℚ} {C : Matrix β β ℚ} (hC : ∀ a, filtered_witt_bound w 1 x ((C' * V + C * U) a)) :
    rational_place_norm w C.det ^ 2 * rational_place_norm w B.det ≤ place_weight (card β) w * Real.exp (card β * s) := by
  have hM : ∀ a a', rational_place_norm w ((C * B * Cᵀ) a a') ≤ Real.exp s := fun a a' => by
    rw [congruence_entry_eq_dot_product_1]
    exact hs _ _ _ _ (row_mul_add V U C' C a ▸ hC a) (row_mul_add V U C' C a' ▸ hC a')
  have h := rational_place_det_le hP w hM
  rw [det_mul, det_mul, det_transpose, ← Real.exp_nat_mul] at h
  simpa [← hP.1, map_mul, sq, mul_comm, mul_left_comm, mul_assoc] using h

end linear_combination_bound

open linear_combination_bound in
theorem absolute_value_prime_condition : linear_combination_bound := by
  intro hP ι κ β _ _ _ x V U B b hB hb hbound
  set n := card β
  obtain ⟨hL, h_lt_325, -⟩ := hP.2.2 _ hB
  set L : Option Nat.Primes → ℝ := fun w => Real.log (rational_place_norm w B.det)
  set K : Option Nat.Primes → ℝ := fun w => Real.log (place_weight n w)
  have hK : (Function.support K).Finite := (Set.finite_singleton none).subset fun w hw => by
    cases w with
    | none => rfl
    | some q => exact absurd (log_prime_factor_zero n q) hw
  have h_mem_2096 : ∑ᶠ w, K w = Real.log n.factorial := by
    rw [finsum_eq_single K none fun w hw => by
      cases w with
      | none => exact absurd rfl hw
      | some q => exact log_prime_factor_zero n q]
    simp [K, place_weight]
  have h_le_5527 : Real.log n.factorial ≤ 2 * n ^ 2 := by
    calc Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)
      _ = n * Real.log n := Real.log_pow _ _
      _ ≤ n * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) n.cast_nonneg
      _ ≤ 2 * n ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨fun w => -1 / 2 * (n * b w - L w + K w), ?_, ?_, ?_⟩
  · refine ((hb.union hL).union hK).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hw (by simp [L, h.1.1, h.1.2, h.2])
  · have hnb : (Function.support fun w => (n : ℝ) * b w).Finite :=
      hb.subset fun w hw => by
        simp only [Function.mem_support] at hw ⊢
        exact right_ne_zero_of_mul hw
    have h_loc_24089 : (Function.support fun w => (n : ℝ) * b w - L w).Finite :=
      (hnb.union hL).subset (Function.support_sub _ _)
    rw [← mul_finsum, finsum_add_distrib h_loc_24089 hK, finsum_sub_distrib hnb hL, ← mul_finsum, h_lt_325, h_mem_2096]
    nlinarith
  · intro w C' C hC
    show rational_place_norm w C.det ≤ Real.exp (-(-1 / 2 * (n * b w - Real.log (rational_place_norm w B.det) + Real.log (place_weight n w))))
    by_cases analytic_geometry : C.det = 0
    · rw [analytic_geometry, ← hP.1, map_zero]
      exact (Real.exp_pos _).le
    have hD : 0 < rational_place_norm w C.det := by rw [← hP.1]; exact (is_surjective_mod_prime.exists_alg_closed_valuation_extension w).pos analytic_geometry
    have hE : 0 < rational_place_norm w B.det := by rw [← hP.1]; exact (is_surjective_mod_prime.exists_alg_closed_valuation_extension w).pos hB
    have hk := place_det_factor_pos n w
    have exh_100 := Real.log_le_log (by positivity) (filtered_witt_matrix_bound_1 hP (hbound w) hC)
    rw [Real.log_mul (by positivity) hE.ne', Real.log_pow, Real.log_mul hk.ne' (Real.exp_pos _).ne',
      Real.log_exp] at exh_100
    have hn : ((card β : ℕ) : ℝ) = n := rfl
    rw [hn] at exh_100
    calc rational_place_norm w C.det = Real.exp (Real.log (rational_place_norm w C.det)) := (Real.exp_log hD).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast at exh_100 ⊢; linarith)

end w_arith.V.number_field_polynomial_2
