module
public import P.PowerfulPartMulRadicalSqBound_M81656

@[expose] public section

namespace w_arith.FiniteIndexFilters

open AbcStatement_1 Corollaries_1

namespace finite_set_condition_of_selection

theorem prime_product_mul_radical_sq_le (hB : powerful_part_mul_radical_sq_bound) (hR : finite_selection_condition_1) (n k : ℕ) :
    (∏ m ∈ Finset.Ioc n (n + k), prime_level_bound_1 m) * naturalRadical_1 (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 ≤
      (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
  have h1 : (∏ m ∈ Finset.Ioc n (n + k), prime_level_bound_1 m) *
      (∏ m ∈ Finset.Ioc n (n + k), naturalRadical_1 m) ^ 2 ≤ (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun m hm => hB m ?_
    exact lt_of_le_of_lt (Nat.zero_le n) (Finset.mem_Ioc.mp hm).1
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)) h1
  exact hR _ id

theorem prod_ideals_le_pow_sum (n k : ℕ) (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Ioc n (n + k), m ≤ ((1 + k) * n) ^ k := by
  have h := Finset.prod_le_pow_card (Finset.Ioc n (n + k)) (fun m => m) ((1 + k) * n)
    (fun m hm => by
      have := (Finset.mem_Ioc.mp hm).2
      nlinarith)
  simpa [Nat.card_Ioc] using h

theorem rpow_cancel_epsilon (n : ℝ) (hn : 0 < n) (k : ℕ) (ε : ℝ) :
    (n ^ ((k : ℝ) - 1 - ε / 2)) ^ 2 * n ^ (2 + ε) = n ^ (2 * k) := by
  rw [← Real.rpow_natCast (n ^ _), ← Real.rpow_mul hn.le, ← Real.rpow_add hn,
    ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

end finite_set_condition_of_selection

open finite_set_condition_of_selection in
theorem finite_set_condition_holds_1 : finite_set_condition_of_selection := by
  intro hB hR hS k hk ε hε
  obtain ⟨c, hc, uniform_point_valuation_bound⟩ := hS k hk (ε / 2) (by positivity)
  refine ⟨((1 + k : ℝ) ^ (2 * k)) / c ^ 2, fun n hn => ?_⟩
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  have h_loc_1568 := uniform_point_valuation_bound n hn
  have hlo_118 : (0 : ℝ) < naturalRadical_1 P := lt_of_lt_of_le (by positivity) h_loc_1568
  have h_loc_3471 : ((∏ m ∈ Finset.Ioc n (n + k), prime_level_bound_1 m : ℕ) : ℝ) * (naturalRadical_1 P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast prime_product_mul_radical_sq_le hB hR n k
  have hle_118 : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast prod_ideals_le_pow_sum n k hn
  have hP2 : (P : ℝ) ^ 2 ≤ ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hle_118 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
        rw [← rpow_cancel_epsilon (n : ℝ) form_nonneg_of_mem k ε, ← hx]
        field_simp
  have hcx : (c * x) ^ 2 ≤ (naturalRadical_1 P : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_1568 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), prime_level_bound_1 m : ℕ) : ℝ) * (naturalRadical_1 P : ℝ) ^ 2 ≤
      ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (naturalRadical_1 P : ℝ) ^ 2 :=
    h_loc_3471.trans (hP2.trans (mul_le_mul_of_nonneg_left hcx (by positivity)))
  have := le_of_mul_le_mul_right hfin (pow_pos hlo_118 2)
  simpa using this

end w_arith.FiniteIndexFilters
