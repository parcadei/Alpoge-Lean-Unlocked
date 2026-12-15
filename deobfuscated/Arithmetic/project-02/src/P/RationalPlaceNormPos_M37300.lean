module
public import P.PolynomialSizeBoundsMono_M20204

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.mv_polynomial_reduction_condition_1
open Matrix w_arith.V.weighted_order_bound
open Fintype (card)

private theorem rational_place_norm_mul (w : Option Nat.Primes) (x y : ℚ) : rational_place_norm w (x * y) = rational_place_norm w x * rational_place_norm w y := by
  cases w with
  | none => simp [rational_place_norm, abs_mul]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [rational_place_norm, padicNorm.mul]

private theorem rational_place_norm_one (w : Option Nat.Primes) : rational_place_norm w 1 = 1 := by
  cases w with
  | none => simp [rational_place_norm]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [rational_place_norm]

private theorem rational_place_norm_pow (w : Option Nat.Primes) (x : ℚ) (n : ℕ) : rational_place_norm w (x ^ n) = rational_place_norm w x ^ n := by
  induction n with
  | zero => simp [rational_place_norm_one]
  | succ n ih => rw [pow_succ, rational_place_norm_mul, ih, pow_succ]

private theorem rational_place_norm_pos_1 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < rational_place_norm w x := by
  cases w with
  | none => simpa [rational_place_norm] using hx
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (fun h => hx (padicNorm.zero_of_padicNorm_eq_zero h.symm))
    simpa [rational_place_norm] using h

theorem rational_matrix_bound_antitone {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (hG : G' ≤ G) (h : rational_matrix_bound_3 x V U G) : rational_matrix_bound_3 x V U G' := by
  obtain ⟨o, ho, hs, hb⟩ := h
  exact ⟨o, ho, hG.trans hs, hb⟩

theorem rational_matrix_local_weight_bound {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (x : ι → ℚ)
    (x' : ι' → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (U' : Matrix β ι' ℚ) (G : ℝ) (c : Option Nat.Primes → ℚ)
    (hc : ∀ w, c w ≠ 0) (hfin : (Function.support fun w => c w - 1).Finite)
    (hlift : ∀ w (y : β → ℚ), filtered_witt_bound w 1 x' (y ᵥ* U') → ∃ y' : κ → ℚ, filtered_witt_bound w 1 x (y' ᵥ* V + (c w • y) ᵥ* U))
    (h : rational_matrix_bound_3 x V U G) : rational_matrix_bound_3 x' (empty_row_matrix ι') U' (G + card β * ∑ᶠ w, Real.log (rational_place_norm w (c w))) := by
  obtain ⟨o, ho, hs, hb⟩ := h
  set l : Option Nat.Primes → ℝ := fun w => Real.log (rational_place_norm w (c w)) with hl
  have h_finite_126 : (Function.support l).Finite := by
    refine hfin.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [hl]
    rw [sub_eq_zero.1 h1, rational_place_norm_one, Real.log_one]
  have h_loc_1590 : (Function.support fun w => (card β : ℝ) * l w).Finite :=
    h_finite_126.subset (Function.support_mul_subset_right _ _)
  refine ⟨fun w => o w + card β * l w, (ho.union h_loc_1590).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho h_loc_1590, ← mul_finsum]
    linarith
  · intro w C' C hC
    have height_bihomogeneous_le : ∀ a, filtered_witt_bound w 1 x' (C a ᵥ* U') := by
      intro a
      have := hC a
      have e : (C' * empty_row_matrix ι' + C * U') a = C a ᵥ* U' := by
        simp [empty_row_matrix]
        rfl
      rwa [e] at this
    choose y' hy' using fun a => hlift w (C a) (height_bihomogeneous_le a)
    have key := hb w (Matrix.of y') (c w • C) (by
      intro a
      have e : (Matrix.of y' * V + (c w • C) * U) a = y' a ᵥ* V + (c w • C a) ᵥ* U := by
        rfl
      rw [e]
      exact hy' a)
    rw [Matrix.det_smul, rational_place_norm_mul, rational_place_norm_pow] at key
    have hpos : 0 < rational_place_norm w (c w) ^ card β := pow_pos (rational_place_norm_pos_1 w (hc w)) _
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : rational_place_norm w (c w) ^ card β = Real.exp (card β * l w) := by
      simp only [hl]
      rw [← Real.log_pow, Real.exp_log hpos]
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at key
    show rational_place_norm w C.det ≤ Real.exp (-(o w + card β * l w))
    rw [show -(o w + card β * l w) = -o w - card β * l w by ring, Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp (card β * l w)) (rational_place_norm w C.det)]

end w_arith.V.number_field_polynomial_2.mv_polynomial_reduction_condition_1
