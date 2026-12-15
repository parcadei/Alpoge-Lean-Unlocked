module
public import P.PrimeCutoff_M60889

@[expose] public section

namespace w_arith.FiniteIndexFilters

namespace finite_prime_set_condition

theorem sum_reciprocal_sq_interval_le (M : ℕ) (hM : 1 ≤ M) (n : ℕ) :
    ∑ m ∈ Finset.Ico (M + 1) (M + 1 + n), 1 / (m : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show M + 1 + (n + 1) = (M + 1 + n) + 1 by ring,
      Finset.sum_Ico_succ_top (by omega)]
    have hpos : (0 : ℝ) < (M + n : ℕ) := by exact_mod_cast (by omega : 0 < M + n)
    have key : 1 / ((M + 1 + n : ℕ) : ℝ) ^ 2 ≤
        1 / ((M + n : ℕ) : ℝ) - 1 / ((M + (n + 1) : ℕ) : ℝ) := by
      have e1 : ((M + 1 + n : ℕ) : ℝ) = (M + n : ℕ) + 1 := by push_cast; ring
      have e2 : ((M + (n + 1) : ℕ) : ℝ) = (M + n : ℕ) + 1 := by push_cast; ring
      rw [e1, e2, div_sub_div _ _ hpos.ne' (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

theorem inv_floor_le_two_div (y : ℝ) (hy : 1 ≤ y) : 1 / (⌊y⌋₊ : ℝ) ≤ 2 / y := by
  have h1 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.one_le_floor_iff y |>.mpr hy
  have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

end finite_prime_set_condition

open finite_prime_set_condition in
theorem finite_prime_criterion : finite_prime_set_condition := by
  intro y hy T hT
  set M := ⌊y⌋₊ with h_arg_5284
  have hM : 1 ≤ M := Nat.one_le_floor_iff y |>.mpr hy
  set n := T.sup id with hn
  have hsub : T ⊆ Finset.Ico (M + 1) (M + 1 + n) := by
    intro m hm
    have hlt : M < m := (Nat.floor_lt (by linarith)).mpr (hT m hm)
    have hle : m ≤ n := Finset.le_sup (f := id) hm
    simp only [Finset.mem_Ico]
    omega
  calc ∑ m ∈ T, 1 / (m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Ico (M + 1) (M + 1 + n), 1 / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / (M : ℝ) - 1 / ((M + n : ℕ) : ℝ) := sum_reciprocal_sq_interval_le M hM n
    _ ≤ 1 / (M : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((M + n : ℕ) : ℝ) := by positivity
        linarith
    _ ≤ 2 / y := inv_floor_le_two_div y hy

end w_arith.FiniteIndexFilters
