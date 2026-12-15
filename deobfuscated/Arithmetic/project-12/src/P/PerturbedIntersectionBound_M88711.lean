module

public import P.ExistsUniformTraceBound_M64137

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace specialization_growth_condition_1

theorem neg_mul_log_le_tangent_1 {w m N : ℝ} (hw : 0 ≤ w) (h_lt_729 : w ≤ m) (hN : 0 < N) :
    Real.negMulLog w ≤ w * (Real.log N - Real.log m) + (m / N - w) := by
  rcases hw.eq_or_lt with rfl | hw
  · simpa using div_nonneg h_lt_729 hN.le
  · have hm : 0 < m := hw.trans_le h_lt_729
    have h := Real.log_le_sub_one_of_pos (show 0 < m / (N * w) by positivity)
    rw [Real.log_div hm.ne' (by positivity), Real.log_mul hN.ne' hw.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hw.le
    have e : w * (m / (N * w) - 1) = m / N - w := by field_simp
    rw [e] at h'
    rw [Real.negMulLog]
    linarith

theorem sum_neg_mul_log_le {J : Type} (s : Finset J) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, Real.negMulLog (w i) ≤
      Real.negMulLog (∑ i ∈ s, w i) + (∑ i ∈ s, w i) * Real.log s.card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine (Finset.sum_le_sum fun i hi =>
    neg_mul_log_le_tangent_1 (hw i) (Finset.single_le_sum (fun j _ => hw j) hi) hN).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Real.negMulLog]
  field_simp
  ring

def perturbed_intersection_bound {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) : ℕ := ∑ i, if v j i = 0 then 0 else 1

theorem intersection_bound_eq_support_card {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) :
    perturbed_intersection_bound v j = (Finset.univ.filter fun i => v j i ≠ 0).card := by
  rw [perturbed_intersection_bound, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : v j i = 0 <;> simp [h]

theorem stochastic_matrix_pairing_nonneg {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}
    (h : SupportedStochasticMatrix v sh w) : 0 ≤ int_real_matrix_pairing v w := by
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
  · refine mul_nonneg (h.nonneg j i) ?_
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  · refine Real.negMulLog_nonneg (h.nonneg j i) ?_
    rw [← h.row j]
    exact Finset.single_le_sum (fun i _ => h.nonneg j i) (Finset.mem_univ i)

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {u : ρ → ℝ} {sh : κ → ℝ}
  {w : Matrix ρ (ρ ⊕ κ) ℝ}

section SplitIndexSystem
variable (h : SupportedStochasticMatrix (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
include h

theorem left_apply_ne {j j' : ρ} (hj : j ≠ j') : w j (.inl j') = 0 :=
  h.supp j _ (by simp [Matrix.one_apply_ne hj])

theorem left_apply_self (j : ρ) : w j (.inl j) = u j := by
  have := h.col (.inl j)
  rwa [Finset.sum_eq_single j (fun j' _ hj => left_apply_ne h hj) (by simp)] at this

theorem sum_right_weights (j : ρ) : ∑ i, w j (.inr i) = 1 - u j := by
  have := h.row j
  rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun j' _ hj => left_apply_ne h hj.symm) (by simp),
    left_apply_self h] at this
  linarith

theorem matrix_pairing_entropy_decomposition : int_real_matrix_pairing (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w =
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| +
      ∑ j, (Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i))) := by
  rw [int_real_matrix_pairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun j' _ hj => by simp [left_apply_ne h hj.symm]) (by simp),
    left_apply_self h, Finset.sum_add_distrib]
  simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply_eq, Int.cast_one, abs_one,
    Real.log_one]
  ring

theorem row_entropy_le_bin_entropy_add_log (c : ℕ) (j : ρ) : Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i)) ≤
    Real.binEntropy (u j) + Real.log (c + perturbed_intersection_bound v j : ℕ) := by
  set s := Finset.univ.filter fun i => v j i ≠ 0 with hs
  have hoff : ∀ i ∈ Finset.univ, i ∉ s → w j (.inr i) = 0 := fun i _ hi =>
    h.supp j _ (by simpa [hs] using hi)
  have hsum : ∑ i ∈ s, w j (.inr i) = 1 - u j := by
    rw [Finset.sum_subset s.subset_univ hoff, sum_right_weights h]
  have h_loc_576 := sum_neg_mul_log_le s (fun i => w j (.inr i)) fun i => h.nonneg j _
  rw [hsum, Finset.sum_subset s.subset_univ fun i hi hi' => by rw [hoff i hi hi', Real.negMulLog_zero]] at h_loc_576
  have hu : 0 ≤ u j := left_apply_self h j ▸ h.nonneg j _
  have exh_100 : Real.log s.card ≤ Real.log (c + perturbed_intersection_bound v j : ℕ) := by
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · refine Real.log_le_log (by exact_mod_cast h0) ?_
      rw [intersection_bound_eq_support_card]
      exact_mod_cast Nat.le_add_left _ _
  have hpos := mul_nonneg hu (Real.log_natCast_nonneg s.card)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

theorem weighted_log_sum_le_dual {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) :
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| ≤ ∑ i, lam i * sh i - ∑ j, a j * (1 - u j) := by
  have h_loc_5629 : ∀ j i, w j (.inr i) * Real.log |(v j i : ℝ)| ≤ lam i * w j (.inr i) - a j * w j (.inr i) := by
    intro j i
    by_cases h0 : v j i = 0
    · simp [h.supp j (.inr i) h0]
    · have := mul_le_mul_of_nonneg_left (hl j i h0) (h.nonneg j (.inr i))
      linarith
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => h_loc_5629 j i).trans (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_right_weights h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h.col, Sum.elim_inr]

theorem block_matrix_entropy_bound {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) (c : ρ → ℕ) :
    int_real_matrix_pairing (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w ≤ ∑ i, lam i * sh i - ∑ j, a j +
      ∑ j, (a j * u j + Real.binEntropy (u j)) + ∑ j, Real.log (c j + perturbed_intersection_bound v j : ℕ) := by
  have h1 := weighted_log_sum_le_dual h hl
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => row_entropy_le_bin_entropy_add_log h (c j) j
  rw [matrix_pairing_entropy_decomposition h]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1 h2 ⊢
  linarith

end SplitIndexSystem

end specialization_growth_condition_1
end Ari_102
